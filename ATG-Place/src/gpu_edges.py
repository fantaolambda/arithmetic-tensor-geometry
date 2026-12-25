"""
Full-net, zero-sampling edge-explicit CUDA pattern router (Revision 4).

Evaluates EVERY placement across all 10 ICCAD04 circuits x 3 seeds x 4 modes (120 layouts):
  - Independent horizontal strip-sweep legality verification (`check(c, x, y)`) on 120/120 layouts.
  - Exact trunk extraction over 100% of nets (no net skipping, no pin subsampling, assert unique net coverage).
  - Exact per-edge demand expansion (assert total edge count conservation).
  - Four transparent routing capacity protocols (each calibrated per (circuit, seed) from WA-HPWL):
      Protocol A   : Baseline-calibrated anisotropic 85th-percentile per-direction capacities (Manh & Oct, scales 0.9/1.0/1.1)
      Protocol B   : Budget-matched balanced Octilinear capacities conserving exact total grid-edge capacity B_A = sum(N_j * C_j^A)
                     with N_H = N_V = G*(G-1) = 4032 and N_D1 = N_D2 = (G-1)^2 = 3969, w = (1, 1, 1, 1) (scales 0.9/1.0/1.1)
      Protocol B07 : Budget-matched weighted Octilinear sensitivity with w = (1, 1, 0.7, 0.7) (scales 0.9/1.0/1.1)
      Protocol C   : Cross-fabric Manhattan-budget-matched Octilinear control (B_C = N_H*C_H^Manh + N_V*C_V^Manh, w=(1,1,1,1), scale 1.0)
  - Sole official routing data source: writes `results/routing/gpu_edges.csv`, `results/routing/capacities.json`,
    and `results/verification/legality.json`.
"""
import argparse
import csv
import json
import os
import sys
import time
from pathlib import Path
import numpy as np
import torch as t

os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.bookshelf import parse_bookshelf
from src.global_router import extract_two_pin_trunks

G = 64
D = G * G
N_H = G * (G - 1)       # 4032 horizontal edges
N_V = G * (G - 1)       # 4032 vertical edges
N_D1 = (G - 1) * (G - 1)  # 3969 +45 deg diagonal edges
N_D2 = (G - 1) * (G - 1)  # 3969 -45 deg diagonal edges
EDGE_COUNTS_MANH = np.array([N_H, N_V], dtype=np.float64)
EDGE_COUNTS_OCT = np.array([N_H, N_V, N_D1, N_D2], dtype=np.float64)

CIRCUITS = ["ibm01", "ibm02", "ibm03", "ibm04", "ibm06", "ibm07", "ibm08", "ibm10", "ibm12", "ibm18"]
SEEDS = [42, 137, 2026]
MODES = ["hpwl", "atg4", "atg8", "atg_hybrid"]


def check(c, x, y, tol: float = 1e-5) -> dict:
    """Independent horizontal strip-sweep legality verifier (exact boundary touching allowed)."""
    n = c.num_movable
    assert len(x) == c.num_nodes
    assert np.array_equal(x[n:], c.node_x[n:]), "Fixed terminal X modified!"
    assert np.array_equal(y[n:], c.node_y[n:]), "Fixed terminal Y modified!"
    l = x[:n] - c.node_w[:n] / 2.0
    b = y[:n] - c.node_h[:n] / 2.0
    r = l + c.node_w[:n]
    u = b + c.node_h[:n]
    assert np.all((l >= c.xl - tol) & (r <= c.xh + tol) & (b >= c.yl - tol) & (u <= c.yh + tol)), "Die boundary violation!"
    std = ~c.is_macro
    max_x_site_err = float(np.max(np.abs(l - np.rint(l))))
    max_row_err = float(np.max(np.abs((b[std] - c.yl) / c.row_height - np.rint((b[std] - c.yl) / c.row_height))))
    assert max_x_site_err < tol, f"Integer X-site error {max_x_site_err}"
    assert max_row_err < tol, f"Row alignment error {max_row_err}"

    ys = np.unique(np.r_[b, u])
    a = np.searchsorted(ys, b)
    z = np.searchsorted(ys, u)
    assert (z > a).all()
    ids = np.repeat(np.arange(n), z - a)
    bins = np.repeat(a - np.cumsum(z - a) + (z - a), z - a) + np.arange(len(ids))
    ix = np.lexsort((l[ids], bins))
    m = ids[ix]
    assert not np.any((bins[ix][1:] == bins[ix][:-1]) & (l[m[1:]] < r[m[:-1]] - tol)), "Strip-sweep overlap detected!"
    return {
        "passed": True,
        "num_movable": int(n),
        "num_fixed_verified": int(c.num_nodes - n),
        "max_x_site_err": max_x_site_err,
        "max_row_err": max_row_err,
    }


def _vec(v):
    return t.as_tensor(v, device="cuda", dtype=t.long)


def paths(c, x, y, octi: bool):
    a, b, e, f, nids = extract_two_pin_trunks(c, x, y, "octilinear" if octi else "manhattan")
    assert len(np.unique(nids)) == c.num_nets, f"Net coverage mismatch: {len(np.unique(nids))} != {c.num_nets}"
    ax, ay = np.abs(a - e), np.abs(b - f)
    length = np.maximum(ax, ay) + (np.sqrt(2.0) - 1.0) * np.minimum(ax, ay) if octi else ax + ay
    q_trunk = float(0.5 * (length ** 2).sum() / ((c.xh - c.xl) ** 2 + (c.yh - c.yl) ** 2))

    def cell(v, lo, hi):
        return _vec(np.clip(np.floor((v - lo) * G / (hi - lo)), 0, G - 1))

    x0, x1 = cell(a, c.xl, c.xh), cell(e, c.xl, c.xh)
    y0, y1 = cell(b, c.yl, c.yh), cell(f, c.yl, c.yh)
    dx = x1 - x0
    dy = y1 - y0
    sx = dx.sign()
    sy = dy.sign()
    nx = dx.abs()
    ny = dy.abs()
    m = t.minimum(nx, ny) if octi else t.zeros_like(nx)
    lens = nx + ny - m
    idx = t.repeat_interleave(t.arange(len(lens), device="cuda"), lens)
    j = t.arange(len(idx), device="cuda") - (lens.cumsum(0) - lens)[idx]

    def cand(reverse: bool):
        k = lens[idx] - 1 - j if reverse else j

        def prefix(h):
            pa = t.minimum(h, nx[idx])
            pb = t.minimum(h, ny[idx]) if octi else t.clamp(h - nx[idx], min=0)
            return pa * sx[idx], pb * sy[idx]

        pa, pb = prefix(k)
        paa, pbb = prefix(k + 1)
        if reverse:
            ux, uy = x1[idx] - pa, y1[idx] - pb
            vx, vy = x1[idx] - paa, y1[idx] - pbb
        else:
            ux, uy = x0[idx] + pa, y0[idx] + pb
            vx, vy = x0[idx] + paa, y0[idx] + pbb
        assert bool((t.maximum((ux - vx).abs(), (uy - vy).abs()) == 1).all())
        kind = t.where(ux == vx, 1, t.where(uy == vy, 0, t.where((ux - vx) * (uy - vy) > 0, 2, 3)))
        assert bool((kind < (4 if octi else 2)).all())
        return kind * D + t.minimum(ux, vx) * G + t.minimum(uy, vy)

    return idx, cand(False), cand(True), len(lens), q_trunk


def calibrate_protocol_a(p, octi: bool) -> list:
    idx, A, _, _, _ = p
    groups = 4 if octi else 2
    out = t.zeros(groups * D, dtype=t.long, device="cuda")
    out.scatter_add_(0, A, t.ones_like(A))
    assert int(out.sum()) == len(idx)
    dem = out.cpu().numpy().reshape(groups, D)
    return [max(4.0, float(np.percentile(h[h > 0], 85))) if (h > 0).any() else 4.0 for h in dem]


def derive_budget_matched_caps(budget: float, weights: tuple) -> list:
    w = np.array(weights, dtype=np.float64)
    denom = float(np.dot(EDGE_COUNTS_OCT, w))
    caps = (budget * w / denom).tolist()
    recheck = float(np.dot(EDGE_COUNTS_OCT, np.array(caps, dtype=np.float64)))
    assert abs(recheck - budget) < 1e-6, f"Budget mismatch: {recheck} vs {budget}"
    return caps


def route(p, octi: bool, base: list, scale: float) -> dict:
    idx, A, B, n_trunks, q_trunk = p
    groups = 4 if octi else 2

    def count(edges):
        out = t.zeros(groups * D, dtype=t.long, device="cuda")
        out.scatter_add_(0, edges, t.ones_like(edges))
        assert int(out.sum()) == len(idx), "Edge traversal conservation violated!"
        return out

    demand = count(A)
    cap = t.as_tensor(base, dtype=t.float64, device="cuda").repeat_interleave(D) * scale
    hist = t.ones_like(cap)
    choice = t.zeros(n_trunks, device="cuda", dtype=t.bool)

    for it in range(3):
        costs = (1e6 * hist * (1.0 + (1.0 + 1.5 * it) * (demand - cap).clamp_min(0.0) / cap)).round().long()
        diff = t.zeros(n_trunks, device="cuda", dtype=t.long)
        diff.scatter_add_(0, idx, costs[A] - costs[B])
        gain = t.where(choice, -diff, diff)
        pos = gain[gain > 0]
        if len(pos):
            cutoff = 1 if it == 2 else int(t.kthvalue(pos, 1 + int(0.35 * (len(pos) - 1))).values)
            choice ^= gain >= cutoff
        demand = count(t.where(choice[idx], B, A))
        hist += 0.5 * (demand - cap).clamp_min(0.0) / cap

    ov = (demand - cap).clamp_min(0.0)
    dem_g = demand.view(groups, D)
    ov_g = ov.view(groups, D)
    trav_dir = [int(dem_g[g].sum().item()) for g in range(groups)]
    tof_dir = [float(ov_g[g].sum().item()) for g in range(groups)]
    assert sum(trav_dir) == len(idx)

    cap_vec = list(base) + ([0.0, 0.0] if not octi else [])
    trav_vec = trav_dir + ([0, 0] if not octi else [])
    tof_vec = tof_dir + ([0.0, 0.0] if not octi else [])
    ec = EDGE_COUNTS_OCT if octi else EDGE_COUNTS_MANH
    budget = float(np.dot(ec, np.array(base, dtype=np.float64)) * scale)

    return {
        "cap_H": round(cap_vec[0] * scale, 6),
        "cap_V": round(cap_vec[1] * scale, 6),
        "cap_D1": round(cap_vec[2] * scale, 6),
        "cap_D2": round(cap_vec[3] * scale, 6),
        "capacity_budget": round(budget, 4),
        "trav_H": trav_vec[0],
        "trav_V": trav_vec[1],
        "trav_D1": trav_vec[2],
        "trav_D2": trav_vec[3],
        "tof_H": round(tof_vec[0], 4),
        "tof_V": round(tof_vec[1], 4),
        "tof_D1": round(tof_vec[2], 4),
        "tof_D2": round(tof_vec[3], 4),
        "tof": round(float(ov.sum().item()), 4),
        "mof": round(float(ov.max().item()), 4),
        "overflowing_edges": int((ov > 0).sum().item()),
        "Q_trunk": q_trunk,
        "trunks": int(n_trunks),
        "edges": int(len(idx)),
        "flipped": int(choice.sum().item()),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--circuits", nargs="*", default=CIRCUITS)
    parser.add_argument("--seeds", nargs="*", type=int, default=SEEDS)
    args = parser.parse_args()

    t.use_deterministic_algorithms(False)  # int64 scatter_add_ is exact and deterministic in value!
    assert t.cuda.is_available(), "CUDA required for gpu_edges.py"
    print(f"=== ATG-Place Revision 4 Full-Net Edge Router | GPU: {t.cuda.get_device_name(0)} ===")

    res_root = ROOT / "results"
    routing_dir = res_root / "routing"
    verif_dir = res_root / "verification"
    routing_dir.mkdir(parents=True, exist_ok=True)
    verif_dir.mkdir(parents=True, exist_ok=True)

    rows = []
    cap_records = {}
    legality_records = []
    t0 = time.perf_counter()

    for cname in args.circuits:
        c = parse_bookshelf(str(ROOT / "benchmarks" / cname), cname)
        ge4 = int((c.net_degree >= 4).sum())
        for seed in args.seeds:
            # First pass on WA-HPWL baseline to calibrate Protocol A, B, B07, C budgets
            hpwl_npz = res_root / "placement" / cname / str(seed) / "hpwl" / "final.npz"
            with np.load(hpwl_npz) as f:
                hx, hy = f["x"], f["y"]
            p_h_manh = paths(c, hx, hy, octi=False)
            p_h_oct = paths(c, hx, hy, octi=True)
            cap_a_manh = calibrate_protocol_a(p_h_manh, octi=False)
            cap_a_oct = calibrate_protocol_a(p_h_oct, octi=True)
            budget_a_manh = float(np.dot(EDGE_COUNTS_MANH, np.array(cap_a_manh, dtype=np.float64)))
            budget_a_oct = float(np.dot(EDGE_COUNTS_OCT, np.array(cap_a_oct, dtype=np.float64)))
            cap_b_oct = derive_budget_matched_caps(budget_a_oct, (1.0, 1.0, 1.0, 1.0))
            cap_b07_oct = derive_budget_matched_caps(budget_a_oct, (1.0, 1.0, 0.7, 0.7))
            cap_c_oct = derive_budget_matched_caps(budget_a_manh, (1.0, 1.0, 1.0, 1.0))
            del p_h_manh, p_h_oct

            cap_records[f"{cname}_s{seed}"] = {
                "circuit": cname,
                "seed": seed,
                "protocol_A_manh": cap_a_manh,
                "protocol_A_manh_budget": round(budget_a_manh, 4),
                "protocol_A_oct": cap_a_oct,
                "protocol_A_oct_budget": round(budget_a_oct, 4),
                "protocol_B_oct": [round(v, 6) for v in cap_b_oct],
                "protocol_B07_oct": [round(v, 6) for v in cap_b07_oct],
                "protocol_C_oct": [round(v, 6) for v in cap_c_oct],
            }

            for mode in MODES:
                npz_path = res_root / "placement" / cname / str(seed) / mode / "final.npz"
                with np.load(npz_path) as f:
                    x, y = f["x"], f["y"]
                leg = check(c, x, y)
                legality_records.append({"circuit": cname, "seed": seed, "mode": mode, **leg})

                # Manhattan: Protocol A (scales 0.9, 1.0, 1.1)
                p_m = paths(c, x, y, octi=False)
                for scale in (0.9, 1.0, 1.1):
                    rec = route(p_m, False, cap_a_manh, scale)
                    rows.append({
                        "circuit": cname, "seed": seed, "mode": mode, "fabric": "Manh",
                        "protocol": "A", "scale": scale,
                        "nets": c.num_nets, "pins": c.num_pins, "ge4": ge4, **rec,
                    })
                del p_m

                # Octilinear: Protocols A, B, B07 (scales 0.9, 1.0, 1.1) and Protocol C (scale 1.0)
                p_o = paths(c, x, y, octi=True)
                for proto, base_cap, scales in (
                    ("A", cap_a_oct, (0.9, 1.0, 1.1)),
                    ("B", cap_b_oct, (0.9, 1.0, 1.1)),
                    ("B07", cap_b07_oct, (0.9, 1.0, 1.1)),
                    ("C", cap_c_oct, (1.0,)),
                ):
                    for scale in scales:
                        rec = route(p_o, True, base_cap, scale)
                        rows.append({
                            "circuit": cname, "seed": seed, "mode": mode, "fabric": "Oct",
                            "protocol": proto, "scale": scale,
                            "nets": c.num_nets, "pins": c.num_pins, "ge4": ge4, **rec,
                        })
                del p_o
            t.cuda.empty_cache()
            # Print compact progress per (circuit, seed)
            r_sel = {(r["mode"], r["fabric"], r["protocol"], r["scale"]): r["tof"] for r in rows[-52:]}
            print(
                f"  {cname} s={seed:4d} | Manh-A: B={r_sel[('hpwl','Manh','A',1.0)]:.0f} 4={r_sel[('atg4','Manh','A',1.0)]:.0f} 8={r_sel[('atg8','Manh','A',1.0)]:.0f} H={r_sel[('atg_hybrid','Manh','A',1.0)]:.0f} | "
                f"Oct-A: B={r_sel[('hpwl','Oct','A',1.0)]:.0f} 4={r_sel[('atg4','Oct','A',1.0)]:.0f} 8={r_sel[('atg8','Oct','A',1.0)]:.0f} | "
                f"Oct-B: B={r_sel[('hpwl','Oct','B',1.0)]:.0f} 4={r_sel[('atg4','Oct','B',1.0)]:.0f} 8={r_sel[('atg8','Oct','B',1.0)]:.0f}"
            )

    csv_path = routing_dir / "gpu_edges.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    (routing_dir / "capacities.json").write_text(json.dumps(cap_records, indent=2), encoding="utf-8")
    leg_summary = {
        "total_checked": len(legality_records),
        "all_passed": all(r["passed"] for r in legality_records),
        "records": legality_records,
    }
    (verif_dir / "legality.json").write_text(json.dumps(leg_summary, indent=2), encoding="utf-8")
    print(f"\nCompleted {len(rows)} routing evaluations & {len(legality_records)}/{len(legality_records)} legality checks in {time.perf_counter()-t0:.1f}s.")
    print(f"Saved: {csv_path}")


if __name__ == "__main__":
    main()
