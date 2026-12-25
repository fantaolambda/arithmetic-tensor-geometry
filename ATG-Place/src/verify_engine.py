"""Unit tests and ibm01 smoke test for the GPU ATG-Place engine."""

import os
import sys
import torch

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from src.bookshelf import parse_bookshelf
from src.electrostatic import ElectrostaticDensityGPU
from src.wirelength import CroftonATGWirelengthGPU
from src.placer import run_atg_place


def main():
    bench_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "benchmarks"))
    c0 = parse_bookshelf(os.path.join(bench_root, "ibm01"), "ibm01")
    term_area = float((c0.node_w[c0.num_movable:] * c0.node_h[c0.num_movable:]).sum())
    print(f"ibm01 terminal total area = {term_area:.1f} (vs die area {(c0.xh-c0.xl)*(c0.yh-c0.yl):.1f})")

    print("\n=== 1. Exact Finite-Difference Gradient Check (GPU, small synthetic netlist) ===")
    dev = torch.device("cuda")
    # Small 12-node, 8-net synthetic problem so float32 sums have <1e-5 relative ULP error
    torch.manual_seed(7)
    n_mov, n_term = 10, 2
    pin_node = torch.tensor([0, 1, 2, 1, 3, 4, 2, 5, 6, 10, 3, 7, 8, 9, 11, 0, 5, 9, 4, 7], dtype=torch.long)
    pin_net = torch.tensor([0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5], dtype=torch.long)
    pin_dx = torch.zeros(len(pin_node), dtype=torch.float32)
    pin_dy = torch.zeros(len(pin_node), dtype=torch.float32)
    net_w = torch.ones(6, dtype=torch.float32)
    wl_small = CroftonATGWirelengthGPU(pin_node, pin_net, pin_dx, pin_dy, net_w, 6, n_mov + n_term, n_mov, device=dev)
    mx = torch.linspace(10.0, 90.0, n_mov, device=dev)
    my = torch.tensor([20.0, 75.0, 35.0, 82.0, 15.0, 60.0, 45.0, 90.0, 28.0, 66.0], device=dev)
    tx = torch.tensor([0.0, 100.0], device=dev)
    ty = torch.tensor([0.0, 100.0], device=dev)
    eps = 1e-2
    for mode in ["hpwl", "atg4", "atg8", "atg_hybrid"]:
        _, gwx, gwy = wl_small.value_and_grad(mx, my, tx, ty, gamma=10.0, mode=mode, blend_alpha=0.35)
        max_rel = 0.0
        for idx in range(n_mov):
            xp = mx.clone(); xp[idx] += eps
            xm = mx.clone(); xm[idx] -= eps
            vp, _, _ = wl_small.value_and_grad(xp, my, tx, ty, gamma=10.0, mode=mode, blend_alpha=0.35)
            vm, _, _ = wl_small.value_and_grad(xm, my, tx, ty, gamma=10.0, mode=mode, blend_alpha=0.35)
            fd = (vp - vm) / (2.0 * eps)
            ana = float(gwx[idx].item())
            rel = abs(fd - ana) / max(abs(ana), abs(fd), 1e-4)
            max_rel = max(max_rel, rel)
        print(f"  WL {mode:10s} | max_rel_err across all {n_mov} cells = {max_rel:.2e}")

    # Electrostatic field check: verify Ex == -d(psi)/dx on a smooth sinusoidal charge distribution
    M = 64
    nw = torch.full((n_mov,), 4.0, device=dev)
    nh = torch.full((n_mov,), 4.0, device=dev)
    dens_small = ElectrostaticDensityGPU(0.0, 100.0, 0.0, 100.0, nw, nh, n_mov, num_bins=M, device=dev)
    from src.electrostatic import _dct2_1d, _idct2_1d, _idst2_1d
    u_grid = (torch.arange(M, device=dev, dtype=torch.float32) + 0.5) * (100.0 / M)
    xg, yg = torch.meshgrid(u_grid, u_grid, indexing="ij")
    # Smooth test density rho(x,y) = cos(2*pi*x/100) * cos(3*pi*y/100)
    # Exact analytical solution: psi = rho / (wx^2 + wy^2), Ex = -dpsi/dx = (wx/(wx^2+wy^2)) * sin(wx*x)*cos(wy*y)
    wx_t = 2.0 * 3.141592653589793 / 100.0
    wy_t = 3.0 * 3.141592653589793 / 100.0
    rho_test = torch.cos(wx_t * xg) * torch.cos(wy_t * yg)
    a_test = _dct2_1d(_dct2_1d(rho_test, dim=0), dim=1) * dens_small.dct_norm
    psi_num = _idct2_1d(_idct2_1d(a_test * dens_small.inv_denom, dim=0), dim=1)
    Ex_num = _idct2_1d(_idst2_1d(a_test * dens_small.wx_over_denom, dim=0), dim=1)
    Ey_num = _idst2_1d(_idct2_1d(a_test * dens_small.wy_over_denom, dim=0), dim=1)
    psi_exact = rho_test / (wx_t**2 + wy_t**2)
    Ex_exact = (wx_t / (wx_t**2 + wy_t**2)) * torch.sin(wx_t * xg) * torch.cos(wy_t * yg)
    Ey_exact = (wy_t / (wx_t**2 + wy_t**2)) * torch.cos(wx_t * xg) * torch.sin(wy_t * yg)
    print(
        f"  Poisson Spectral Exactness | psi_err={(psi_num - psi_exact).abs().max().item():.2e} "
        f"Ex_err={(Ex_num - Ex_exact).abs().max().item():.2e} "
        f"Ey_err={(Ey_num - Ey_exact).abs().max().item():.2e}"
    )
    # Also verify repulsive force direction between two charges at (30, 50) and (50, 50)
    x2 = torch.tensor([30.0, 50.0], device=dev)
    y2 = torch.tensor([50.0, 50.0], device=dev)
    d2 = ElectrostaticDensityGPU(0.0, 100.0, 0.0, 100.0, torch.tensor([4.0, 4.0], device=dev), torch.tensor([4.0, 4.0], device=dev), 2, num_bins=64, device=dev)
    gx2, gy2, _, _ = d2.field_and_overflow(x2, y2)
    print(f"  Two-charge repulsion check (expect gx[0]>0 to push left, gx[1]<0 to push right): gx={gx2.tolist()} gy={gy2.tolist()}")

    print("\n=== 2. Smoke Test ibm01 & ibm04 on RTX 5080 (All 4 Modes, td=1.0 + Fillers + Backtracking + Abacus) ===")
    for cname in ["ibm01", "ibm04"]:
        cc = parse_bookshelf(os.path.join(bench_root, cname), cname)
        print(f"--- {cname} ---")
        for mode in ["hpwl", "atg4", "atg8", "atg_hybrid"]:
            res = run_atg_place(cc, mode=mode, max_iters=650, target_overflow=0.06, target_density=1.0, verbose=False)
            gp = res["gp_metrics"]
            lg = res["lg_metrics"]
            print(
                f"{mode:10s} | fil={res['num_fillers']:5d} it={res['iters']:3d} t={res['gp_runtime_sec']:5.2f}s "
                f"ovfl={res['gp_overflow']*100:5.2f}% | "
                f"GP HPWL={gp['HPWL']/1e6:.3f}M Oct={gp['OctATG_WL']/1e6:.3f}M ATG16={gp['ATG16_Euclid_WL']/1e6:.3f}M | "
                f"LG HPWL={lg['HPWL']/1e6:.3f}M Oct={lg['OctATG_WL']/1e6:.3f}M ATG16={lg['ATG16_Euclid_WL']/1e6:.3f}M | "
                f"RSMT={lg['RSMT']/1e6:.3f}M OctMST={lg['OctMST']/1e6:.3f}M EMST={lg['EuclidMST']/1e6:.3f}M "
                f"RUDY_pk={lg['RUDY_peak']:.1f} RUDY_t1={lg['RUDY_top1pct']:.1f}"
            )


if __name__ == "__main__":
    main()
