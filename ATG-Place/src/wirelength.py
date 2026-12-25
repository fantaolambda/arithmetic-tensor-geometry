"""
Vectorized GPU Weighted-Average (WA) Crofton-ATG Wirelength Kernels on CUDA.

Unifies:
- K = 2: Classical DREAMPlace/ePlace WA-HPWL (0°, 90°), normalization tan(pi/4) = 1.0
- K = 4: Octilinear / 2.5D-RDL Crofton-ATG (0°, 45°, 90°, 135°), norm tan(pi/8) = sqrt(2)-1
- K = 8: Isotropic 8-angle Crofton-ATG (0°, 22.5°, ..., 157.5°), norm tan(pi/16)
- Hybrid: Smoothly annealed ATG-8 -> ATG-4 -> HPWL or blended Manhattan + Octilinear
"""

import math
import torch


class CroftonATGWirelengthGPU:
    def __init__(
        self,
        pin_node: torch.Tensor,
        pin_net: torch.Tensor,
        pin_dx: torch.Tensor,
        pin_dy: torch.Tensor,
        net_weight: torch.Tensor,
        num_nets: int,
        num_nodes: int,
        num_movable: int,
        device: torch.device = torch.device("cuda"),
    ):
        self.pin_node = pin_node.to(device=device, dtype=torch.long)
        self.pin_net = pin_net.to(device=device, dtype=torch.long)
        self.pin_dx = pin_dx.to(device=device, dtype=torch.float32)
        self.pin_dy = pin_dy.to(device=device, dtype=torch.float32)
        self.net_weight = net_weight.to(device=device, dtype=torch.float32)
        self.num_nets = num_nets
        self.num_nodes = num_nodes
        self.num_movable = num_movable
        self.device = device

        # Node degree (for ePlace diagonal preconditioner)
        deg = torch.zeros(num_nodes, device=device, dtype=torch.float32)
        deg.index_add_(0, self.pin_node, self.net_weight[self.pin_net])
        self.mov_degree = deg[:num_movable]

        # Precompute angle tables for K = 2, 4, 8, 16
        self._angles = {}
        for K in (2, 4, 8, 16):
            thetas = torch.arange(K, device=device, dtype=torch.float32) * (math.pi / K)
            cK = math.tan(math.pi / (2.0 * K))
            self._angles[K] = (torch.cos(thetas), torch.sin(thetas), cK)

    def _wa_directional_spans(self, proj: torch.Tensor, gamma: float) -> torch.Tensor:
        """
        Compute numerically stable Hsu-Balabanov-Chang Weighted-Average (WA) span
        for every net across all K projection axes simultaneously.
        proj: (num_pins, K) -> returns (num_nets, K)
        """
        num_nets = self.num_nets
        K = proj.shape[1]
        idx = self.pin_net.unsqueeze(1).expand(-1, K)

        # Max-shifted WA upper bound (detach max/min shifts for exact stability)
        with torch.no_grad():
            p_max = torch.full((num_nets, K), -1e30, device=self.device, dtype=proj.dtype)
            p_max.scatter_reduce_(0, idx, proj, reduce="amax", include_self=False)
            p_min = torch.full((num_nets, K), 1e30, device=self.device, dtype=proj.dtype)
            p_min.scatter_reduce_(0, idx, proj, reduce="amin", include_self=False)

        inv_g = 1.0 / max(gamma, 1e-4)
        # Note: proj - p_max <= 0 and p_min - proj <= 0 identically; DO NOT clamp max=0.0
        # because autograd zeroes the derivative right at the max/min pin where arg == 0.0!
        exp_pos = torch.exp(torch.clamp((proj - p_max[self.pin_net]) * inv_g, min=-60.0, max=1.0))
        exp_neg = torch.exp(torch.clamp((p_min[self.pin_net] - proj) * inv_g, min=-60.0, max=1.0))

        sum_ep = torch.zeros((num_nets, K), device=self.device, dtype=proj.dtype)
        sum_en = torch.zeros((num_nets, K), device=self.device, dtype=proj.dtype)
        sum_pep = torch.zeros((num_nets, K), device=self.device, dtype=proj.dtype)
        sum_pen = torch.zeros((num_nets, K), device=self.device, dtype=proj.dtype)

        sum_ep.index_add_(0, self.pin_net, exp_pos)
        sum_en.index_add_(0, self.pin_net, exp_neg)
        sum_pep.index_add_(0, self.pin_net, proj * exp_pos)
        sum_pen.index_add_(0, self.pin_net, proj * exp_neg)

        wa_max = sum_pep / (sum_ep + 1e-12)
        wa_min = sum_pen / (sum_en + 1e-12)
        return wa_max - wa_min

    def value_and_grad(
        self,
        mov_x: torch.Tensor,
        mov_y: torch.Tensor,
        term_x: torch.Tensor,
        term_y: torch.Tensor,
        gamma: float,
        mode: str = "hpwl",
        blend_alpha: float = 0.0,
    ):
        """
        Compute smooth wirelength objective and exact gradient w.r.t. (mov_x, mov_y).
        Modes:
          - 'hpwl'       : K = 2 WA-HPWL (DREAMPlace/ePlace baseline)
          - 'atg4'       : K = 4 Octilinear Crofton-ATG (0°, 45°, 90°, 135°)
          - 'atg8'       : K = 8 Isotropic Crofton-ATG
          - 'atg_hybrid' : (1 - blend_alpha) * ATG-8 + blend_alpha * WA-HPWL
                           (or smooth transition from ATG-8 -> HPWL)
        """
        mx = mov_x.detach().requires_grad_(True)
        my = mov_y.detach().requires_grad_(True)
        all_x = torch.cat([mx, term_x], dim=0)
        all_y = torch.cat([my, term_y], dim=0)
        px = all_x[self.pin_node] + self.pin_dx
        py = all_y[self.pin_node] + self.pin_dy

        if mode == "hpwl":
            cos_t, sin_t, cK = self._angles[2]
            proj = px[:, None] * cos_t[None, :] + py[:, None] * sin_t[None, :]
            spans = self._wa_directional_spans(proj, gamma)
            loss = (self.net_weight * (cK * spans.sum(dim=1))).sum()
        elif mode == "atg4":
            cos_t, sin_t, cK = self._angles[4]
            proj = px[:, None] * cos_t[None, :] + py[:, None] * sin_t[None, :]
            spans = self._wa_directional_spans(proj, gamma)
            loss = (self.net_weight * (cK * spans.sum(dim=1))).sum()
        elif mode == "atg8":
            cos_t, sin_t, cK = self._angles[8]
            proj = px[:, None] * cos_t[None, :] + py[:, None] * sin_t[None, :]
            spans = self._wa_directional_spans(proj, gamma)
            loss = (self.net_weight * (cK * spans.sum(dim=1))).sum()
        elif mode == "atg16":
            cos_t, sin_t, cK = self._angles[16]
            proj = px[:, None] * cos_t[None, :] + py[:, None] * sin_t[None, :]
            spans = self._wa_directional_spans(proj, gamma)
            loss = (self.net_weight * (cK * spans.sum(dim=1))).sum()
        elif mode == "atg_hybrid":
            # Compute K=8 once (note indices 0 and 4 are literally 0° and 90° = HPWL!)
            # Normalize HPWL by pi/4 so expected gradient magnitude matches ATG-8 smoothly
            # during the high-overflow -> low-overflow transition!
            cos_t, sin_t, c8 = self._angles[8]
            proj = px[:, None] * cos_t[None, :] + py[:, None] * sin_t[None, :]
            spans = self._wa_directional_spans(proj, gamma)  # (num_nets, 8)
            wl_atg8 = c8 * spans.sum(dim=1)
            wl_hpwl_scaled = (math.pi / 4.0) * (spans[:, 0] + spans[:, 4])
            loss = (self.net_weight * ((1.0 - blend_alpha) * wl_atg8 + blend_alpha * wl_hpwl_scaled)).sum()
        else:
            raise ValueError(f"Unknown wirelength mode: {mode}")

        gx, gy = torch.autograd.grad(loss, (mx, my))
        return float(loss.item()), gx.detach(), gy.detach()

    @torch.no_grad()
    def exact_hpwl_and_oct(
        self,
        mov_x: torch.Tensor,
        mov_y: torch.Tensor,
        term_x: torch.Tensor,
        term_y: torch.Tensor,
    ):
        """Fast GPU evaluation of exact HPWL (K=2), Octilinear ATG (K=4), and 16-angle ATG."""
        all_x = torch.cat([mov_x, term_x], dim=0)
        all_y = torch.cat([mov_y, term_y], dim=0)
        px = all_x[self.pin_node] + self.pin_dx
        py = all_y[self.pin_node] + self.pin_dy

        cos8, sin8, c8 = self._angles[8]
        proj = px[:, None] * cos8[None, :] + py[:, None] * sin8[None, :]
        idx = self.pin_net.unsqueeze(1).expand(-1, 8)
        p_max = torch.full((self.num_nets, 8), -1e30, device=self.device, dtype=proj.dtype)
        p_min = torch.full((self.num_nets, 8), 1e30, device=self.device, dtype=proj.dtype)
        p_max.scatter_reduce_(0, idx, proj, reduce="amax", include_self=False)
        p_min.scatter_reduce_(0, idx, proj, reduce="amin", include_self=False)
        spans = p_max - p_min  # (num_nets, 8)

        # Indices 0, 4 -> 0°, 90° (HPWL)
        hpwl = float((self.net_weight * (spans[:, 0] + spans[:, 4])).sum().item())
        # Indices 0, 2, 4, 6 -> 0°, 45°, 90°, 135° (Octilinear K=4)
        c4 = math.sqrt(2.0) - 1.0
        oct_wl = float((self.net_weight * (c4 * (spans[:, 0] + spans[:, 2] + spans[:, 4] + spans[:, 6]))).sum().item())
        # All 8 angles -> K=8 Crofton-ATG (within 1.96% of exact Euclidean convex-hull half-perimeter)
        atg8_wl = float((self.net_weight * (c8 * spans.sum(dim=1))).sum().item())
        return hpwl, oct_wl, atg8_wl
