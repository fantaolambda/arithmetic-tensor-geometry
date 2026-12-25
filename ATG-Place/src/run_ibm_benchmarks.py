"""
ATG-Place Revision 4 Benchmark Driver (NVIDIA RTX 5080, Deterministic CUDA).

Executes cleanly separated placement & diagnostic stages (ZERO deprecated CPU routing or RC fields):
  1. Same-seed bitwise repeatability check on ibm10 (seed=42 x 3 repeats x 4 modes)
     + same-GP checkpoint replay comparing legacy vs Revision 4 macro legalization & refinement.
  2. Full 120-layout main suite: 10 official ICCAD04 IBM circuits x 3 seeds {42, 137, 2026} x 4 modes
     saving 4-stage coordinates (`gp.npz`, `macro_lg.npz`, `refinement.npz`, `final.npz`) + `metrics.json`
     under `results/placement/<circuit>/<seed>/<mode>/`.
  3. Ablations (seed=42): K-angle discretization (K=2,4,8,16 on ibm01/04/08) and
     fixed-I/O boundary perturbation (0, 22.5, 45 deg on ibm01).
  4. Saves clean `results/tables/placement_summary.csv`, `results/tables/stage_diagnostics.csv`,
     `results/ibm_benchmark_results.json`, and `results/ibm_visual_snapshots.npz`.
"""
import argparse
import copy
import csv
import json
import math
import os
import sys
import time
from pathlib import Path
import numpy as np
import torch

os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.bookshelf import parse_bookshelf
from src.placer import run_atg_place

CIRCUITS = ["ibm01", "ibm02", "ibm03", "ibm04", "ibm06", "ibm07", "ibm08", "ibm10", "ibm12", "ibm18"]
SEEDS = [42, 137, 2026]
MODES = ["hpwl", "atg4", "atg8", "atg_hybrid"]


def rotate_circuit_terminals(circuit, angle_deg: float):
    """Rotate fixed I/O terminal positions around die center and project radially back onto die perimeter."""
    c_rot = copy.deepcopy(circuit)
    if abs(angle_deg) < 1e-6:
        return c_rot
    rad = math.radians(angle_deg)
    ca, sa = math.cos(rad), math.sin(rad)
    cx = 0.5 * (c_rot.xl + c_rot.xh)
    cy = 0.5 * (c_rot.yl + c_rot.yh)
    rx = 0.5 * (c_rot.xh - c_rot.xl)
    ry = 0.5 * (c_rot.yh - c_rot.yl)
    tx = c_rot.node_x[c_rot.num_movable:] - cx
    ty = c_rot.node_y[c_rot.num_movable:] - cy
    nx = tx * ca - ty * sa
    ny = tx * sa + ty * ca
    scale = np.maximum(np.abs(nx) / max(rx, 1e-6), np.abs(ny) / max(ry, 1e-6))
    scale = np.maximum(scale, 1e-6)
    c_rot.node_x[c_rot.num_movable:] = np.clip(cx + nx / scale, c_rot.xl, c_rot.xh).astype(np.float32)
    c_rot.node_y[c_rot.num_movable:] = np.clip(cy + ny / scale, c_rot.yl, c_rot.yh).astype(np.float32)
    return c_rot


def run_ibm10_repeatability_and_replay(c_ibm10, logs_dir: Path):
    """Verify same-seed determinism (3 repeats x 4 modes) and same-GP old-vs-new legalizer replay on ibm10."""
    print("\n[0/4] Running ibm10 Same-Seed Repeatability (3x) & Same-GP Old-vs-New Legalizer Replay...")
    repeat_audit = {}
    replay_audit = {}
    for mode in MODES:
        runs_x = []
        runs_y = []
        runs_hpwl = []
        for rep in range(3):
            res = run_atg_place(
                c_ibm10, mode=mode, max_iters=700, target_overflow=0.06,
                target_density=1.0, use_fillers=True, seed=42, deterministic=True,
                legacy_macro_lg=False, evict_trapped_fillers=True, verbose=False,
            )
            runs_x.append(res["mov_x_lg"])
            runs_y.append(res["mov_y_lg"])
            runs_hpwl.append(res["lg_metrics"]["HPWL"])
            if rep == 0:
                res_new = res
        max_dx = max(float(np.max(np.abs(runs_x[i] - runs_x[0]))) for i in (1, 2))
        max_dy = max(float(np.max(np.abs(runs_y[i] - runs_y[0]))) for i in (1, 2))
        max_dhpwl = max(abs(runs_hpwl[i] - runs_hpwl[0]) for i in (1, 2))
        repeat_audit[mode] = {
            "hpwls": [round(v, 2) for v in runs_hpwl],
            "max_coord_drift_x": max_dx,
            "max_coord_drift_y": max_dy,
            "max_hpwl_drift": max_dhpwl,
            "bitwise_identical": bool(max_dx == 0.0 and max_dy == 0.0),
        }

        # Exact same GP replay with legacy legalizer (legacy_macro_lg=True, evict_trapped_fillers=False)
        res_old = run_atg_place(
            c_ibm10, mode=mode, max_iters=700, target_overflow=0.06,
            target_density=1.0, use_fillers=True, seed=42, deterministic=True,
            legacy_macro_lg=True, evict_trapped_fillers=False, verbose=False,
        )
        gp_diff_x = float(np.max(np.abs(res_old["mov_x_gp"] - res_new["mov_x_gp"])))
        gp_diff_y = float(np.max(np.abs(res_old["mov_y_gp"] - res_new["mov_y_gp"])))
        gp_diff = max(gp_diff_x, gp_diff_y)
        gp_hpwl_diff = abs(float(res_old["stage_diagnostics"]["hpwl_gp"]["total"]) - float(res_new["stage_diagnostics"]["hpwl_gp"]["total"]))
        gp_ovfl_diff = abs(float(res_old["gp_overflow"]) - float(res_new["gp_overflow"]))
        assert gp_diff == 0.0 and gp_hpwl_diff == 0.0 and gp_ovfl_diff == 0.0, (
            f"Same-GP replay diverged before legalization: dx={gp_diff_x}, dy={gp_diff_y}, dhpwl={gp_hpwl_diff}, dovfl={gp_ovfl_diff}"
        )
        replay_audit[mode] = {
            "same_gp_verified_max_diff": gp_diff,
            "same_gp_verified_max_diff_x": gp_diff_x,
            "same_gp_verified_max_diff_y": gp_diff_y,
            "same_gp_verified_hpwl_diff": gp_hpwl_diff,
            "same_gp_verified_ovfl_diff": gp_ovfl_diff,
            "legacy": {
                "stage_diagnostics": res_old["stage_diagnostics"],
                "lg_metrics": res_old["lg_metrics"],
            },
            "revision4": {
                "stage_diagnostics": res_new["stage_diagnostics"],
                "lg_metrics": res_new["lg_metrics"],
            },
        }
        sd_o = res_old["stage_diagnostics"]
        sd_n = res_new["stage_diagnostics"]
        print(
            f"  ibm10 {mode:10s} | 3x drift=({max_dx:.1e},{max_dy:.1e}) | "
            f"OLD: GP={sd_o['hpwl_gp']['total']/1e6:.3f}M -> Mac={sd_o['hpwl_macro_lg']['total']/1e6:.3f}M -> Ref={sd_o['hpwl_refinement']['total']/1e6:.3f}M -> Fin={sd_o['hpwl_final']['total']/1e6:.3f}M (mac_d={sd_o['macro_disp']['mean']:.1f}) | "
            f"V4: Mac={sd_n['hpwl_macro_lg']['total']/1e6:.3f}M -> Ref={sd_n['hpwl_refinement']['total']/1e6:.3f}M -> Fin={sd_n['hpwl_final']['total']/1e6:.3f}M (mac_d={sd_n['macro_disp']['mean']:.1f})"
        )

    out = {"same_seed_repeatability": repeat_audit, "same_gp_replay": replay_audit}
    (logs_dir / "ibm10_repeatability_and_replay.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--circuits", nargs="*", default=CIRCUITS)
    parser.add_argument("--seeds", nargs="*", type=int, default=SEEDS)
    parser.add_argument("--skip-ablations", action="store_true")
    parser.add_argument("--skip-repeat-audit", action="store_true")
    args = parser.parse_args()

    t_all = time.perf_counter()
    res_dir = ROOT / "results"
    place_dir = res_dir / "placement"
    tables_dir = res_dir / "tables"
    logs_dir = res_dir / "logs"
    for d in (place_dir, tables_dir, logs_dir):
        d.mkdir(parents=True, exist_ok=True)

    assert torch.cuda.is_available(), "CUDA GPU required"
    gpu_name = torch.cuda.get_device_name(0)
    print(f"=== ATG-Place Revision 4 Benchmark Suite | Device: {gpu_name} | PyTorch {torch.__version__} ===")

    # Warm up CUDA kernels once
    c_warm = parse_bookshelf(str(ROOT / "benchmarks/ibm01"), "ibm01")
    _ = run_atg_place(c_warm, mode="hpwl", max_iters=30, target_overflow=0.06, verbose=False)
    torch.cuda.synchronize()

    ibm10_audit = None
    if not args.skip_repeat_audit and "ibm10" in args.circuits:
        c_ibm10 = parse_bookshelf(str(ROOT / "benchmarks/ibm10"), "ibm10")
        ibm10_audit = run_ibm10_repeatability_and_replay(c_ibm10, logs_dir)

    print(f"\n[1/4] Running {len(args.circuits)} Circuits x {len(args.seeds)} Seeds x {len(MODES)} Modes = {len(args.circuits)*len(args.seeds)*len(MODES)} Placements...")
    circuit_stats = {}
    placement_rows = []
    stage_rows = []
    main_results_s42 = {}
    all_runs = {}
    visual_snapshots = {}

    for cname in args.circuits:
        c = parse_bookshelf(str(ROOT / "benchmarks" / cname), cname)
        die_area = float((c.xh - c.xl) * (c.yh - c.yl))
        mov_area = float((c.node_w[:c.num_movable] * c.node_h[:c.num_movable]).sum())
        mac_area = float((c.node_w[:c.num_movable][c.is_macro] * c.node_h[:c.num_movable][c.is_macro]).sum())
        circuit_stats[cname] = {
            "num_movable": int(c.num_movable),
            "num_macros": int(c.num_macros),
            "num_terminals": int(c.num_terminals),
            "num_nets": int(c.num_nets),
            "num_pins": int(c.num_pins),
            "num_deg_ge4": int((c.net_degree >= 4).sum()),
            "die_w": round(float(c.xh - c.xl), 1),
            "die_h": round(float(c.yh - c.yl), 1),
            "util_pct": round(100.0 * mov_area / die_area, 2),
            "macro_area_pct": round(100.0 * mac_area / die_area, 2),
        }
        all_runs[cname] = {}
        print(f"\n--- {cname} (mov={c.num_movable:,}, mac={c.num_macros}, nets={c.num_nets:,}, pins={c.num_pins:,}) ---")

        for seed in args.seeds:
            all_runs[cname][str(seed)] = {}
            for mode in MODES:
                res = run_atg_place(
                    c, mode=mode, max_iters=700, target_overflow=0.06,
                    target_density=1.0, use_fillers=True, seed=seed,
                    deterministic=True, legacy_macro_lg=False, evict_trapped_fillers=True, verbose=False,
                )
                leg = res["legality"]
                assert leg["is_strictly_legal"], f"Legality FAILED on {cname} s={seed} {mode}: {leg}"
                gp = res["gp_metrics"]
                lg = res["lg_metrics"]
                sd = res["stage_diagnostics"]

                # Save all 4 stages under results/placement/<circuit>/<seed>/<mode>/
                run_dir = place_dir / cname / str(seed) / mode
                run_dir.mkdir(parents=True, exist_ok=True)

                def build_full(mx, my, dtype):
                    ax = c.node_x.astype(dtype).copy()
                    ay = c.node_y.astype(dtype).copy()
                    ax[:c.num_movable] = mx.astype(dtype)
                    ay[:c.num_movable] = my.astype(dtype)
                    return ax, ay

                for st_name, (mx, my, dt) in (
                    ("gp", (res["mov_x_gp"], res["mov_y_gp"], np.float32)),
                    ("macro_lg", (res["mov_x_maclg"], res["mov_y_maclg"], np.float32)),
                    ("refinement", (res["mov_x_ref"], res["mov_y_ref"], np.float32)),
                    ("final", (res["mov_x_lg"], res["mov_y_lg"], np.float64)),
                ):
                    ax, ay = build_full(mx, my, dt)
                    np.savez_compressed(run_dir / f"{st_name}.npz", x=ax, y=ay)

                record = {
                    "circuit": cname,
                    "seed": seed,
                    "mode": mode,
                    "iters": res["iters"],
                    "num_fillers": res["num_fillers"],
                    "gp_overflow": res["gp_overflow"],
                    "gp_runtime_sec": res["gp_runtime_sec"],
                    "lg_runtime_sec": res["lg_runtime_sec"],
                    "ms_per_iter": round(1000.0 * res["gp_runtime_sec"] / max(1, res["iters"]), 2),
                    "legality": leg,
                    "stage_diagnostics": sd,
                    "gp_metrics": gp,
                    "lg_metrics": lg,
                    "history": res["history"],
                }
                (run_dir / "metrics.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
                all_runs[cname][str(seed)][mode] = {k: v for k, v in record.items() if k != "history"}
                if seed == 42:
                    main_results_s42.setdefault(cname, {})[mode] = record

                placement_rows.append({
                    "circuit": cname, "seed": seed, "mode": mode,
                    "iters": res["iters"], "gp_runtime_sec": res["gp_runtime_sec"],
                    "lg_runtime_sec": res["lg_runtime_sec"], "gp_overflow": res["gp_overflow"],
                    "is_strictly_legal": leg["is_strictly_legal"],
                    "macro_macro_overlaps": leg["macro_macro_overlaps"],
                    "macro_std_overlaps": leg["macro_std_overlaps"],
                    "std_std_overlaps": leg["std_std_overlaps"],
                    "GP_HPWL": round(gp["HPWL"], 1),
                    "GP_OctATG": round(gp["OctATG_WL"], 1),
                    "GP_ATG16": round(gp["ATG16_Euclid_WL"], 1),
                    "LG_HPWL": round(lg["HPWL"], 1),
                    "LG_OctATG": round(lg["OctATG_WL"], 1),
                    "LG_ATG16": round(lg["ATG16_Euclid_WL"], 1),
                    "LG_Steiner_Est": round(lg["RSMT"], 1),
                    "LG_OctMST": round(lg["OctMST"], 1),
                    "LG_EMST": round(lg["EuclidMST"], 1),
                    "LG_HighDeg_Steiner_Est": round(lg["HighDeg_RSMT"], 1),
                    "LG_HighDeg_OctMST": round(lg["HighDeg_OctMST"], 1),
                    "RUDY_peak": round(lg["RUDY_peak"], 2),
                    "RUDY_top1pct": round(lg["RUDY_top1pct"], 2),
                    "RUDY_top5pct": round(lg["RUDY_top5pct"], 2),
                })

                stage_rows.append({
                    "circuit": cname, "seed": seed, "mode": mode,
                    "gp_iters": sd["gp_iters"], "gp_overflow": sd["gp_overflow"],
                    "ref_iters": sd["ref_iters"], "ref_overflow": sd["ref_overflow"],
                    "fillers_evicted": sd["fillers_evicted"],
                    "hpwl_gp": round(sd["hpwl_gp"]["total"], 1),
                    "hpwl_macro_lg": round(sd["hpwl_macro_lg"]["total"], 1),
                    "hpwl_refinement": round(sd["hpwl_refinement"]["total"], 1),
                    "hpwl_final": round(sd["hpwl_final"]["total"], 1),
                    "hpwl_final_std_only": round(sd["hpwl_final"]["std_only"], 1),
                    "hpwl_final_mixed": round(sd["hpwl_final"]["mixed"], 1),
                    "hpwl_final_mac_only": round(sd["hpwl_final"]["mac_only_or_term"], 1),
                    "mac_disp_mean": sd["macro_disp"]["mean"],
                    "mac_disp_p95": sd["macro_disp"]["p95"],
                    "mac_disp_p99": sd["macro_disp"]["p99"],
                    "mac_disp_max": sd["macro_disp"]["max"],
                    "std_ref_disp_mean": sd["std_ref_disp"]["mean"],
                    "std_ref_disp_p95": sd["std_ref_disp"]["p95"],
                    "std_ref_disp_max": sd["std_ref_disp"]["max"],
                    "std_aba_disp_mean": sd["std_abacus_disp"]["mean"],
                    "std_aba_disp_p95": sd["std_abacus_disp"]["p95"],
                    "std_aba_disp_max": sd["std_abacus_disp"]["max"],
                    "std_tot_disp_mean": sd["std_total_disp"]["mean"],
                    "std_tot_disp_p95": sd["std_total_disp"]["p95"],
                    "std_tot_disp_max": sd["std_total_disp"]["max"],
                })

                if seed == 42 and cname in ("ibm01", "ibm04", "ibm10"):
                    visual_snapshots[f"{cname}_{mode}_rudy"] = res["rudy_map"]
                    mac_mask = c.is_macro
                    visual_snapshots[f"{cname}_{mode}_mac_x"] = res["mov_x_lg"][mac_mask]
                    visual_snapshots[f"{cname}_{mode}_mac_y"] = res["mov_y_lg"][mac_mask]
                    visual_snapshots[f"{cname}_{mode}_mac_w"] = c.node_w[:c.num_movable][mac_mask]
                    visual_snapshots[f"{cname}_{mode}_mac_h"] = c.node_h[:c.num_movable][mac_mask]
                    std_idx = np.nonzero(~mac_mask)[0]
                    visual_snapshots[f"{cname}_{mode}_std_x"] = res["mov_x_lg"][std_idx]
                    visual_snapshots[f"{cname}_{mode}_std_y"] = res["mov_y_lg"][std_idx]

                print(
                    f"  s={seed:4d} {mode:10s} | it={res['iters']:3d} gp={res['gp_runtime_sec']:4.2f}s lg={res['lg_runtime_sec']:4.2f}s "
                    f"ov={res['gp_overflow']*100:4.2f}% | GP={gp['HPWL']/1e6:5.2f}M LG={lg['HPWL']/1e6:5.2f}M "
                    f"OctMST={lg['OctMST']/1e6:5.2f}M EMST={lg['EuclidMST']/1e6:5.2f}M RUDY1={lg['RUDY_top1pct']:5.0f}"
                )
        torch.cuda.empty_cache()

    # Save placement_summary.csv & stage_diagnostics.csv
    with (tables_dir / "placement_summary.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(placement_rows[0].keys()))
        w.writeheader()
        w.writerows(placement_rows)
    with (tables_dir / "stage_diagnostics.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(stage_rows[0].keys()))
        w.writeheader()
        w.writerows(stage_rows)

    k_ablation = {}
    rotation_results = {}
    if not args.skip_ablations:
        print("\n[2/4] Running Angular Discretization Ablation (K = 2, 4, 8, 16, seed=42) on ibm01, ibm04, ibm08...")
        for cname in ("ibm01", "ibm04", "ibm08"):
            c = parse_bookshelf(str(ROOT / "benchmarks" / cname), cname)
            k_ablation[cname] = {}
            for K, mname in ((2, "hpwl"), (4, "atg4"), (8, "atg8"), (16, "atg16")):
                if mname in main_results_s42.get(cname, {}):
                    e = main_results_s42[cname][mname]
                else:
                    r = run_atg_place(c, mode=mname, max_iters=700, target_overflow=0.06, target_density=1.0, seed=42, deterministic=True)
                    assert r["legality"]["is_strictly_legal"]
                    e = {
                        "iters": r["iters"], "gp_runtime_sec": r["gp_runtime_sec"],
                        "ms_per_iter": round(1000.0 * r["gp_runtime_sec"] / max(1, r["iters"]), 2),
                        "lg_metrics": r["lg_metrics"], "gp_metrics": r["gp_metrics"],
                    }
                k_ablation[cname][str(K)] = {
                    "mode": mname,
                    "anisotropy_sec": round(1.0 / math.cos(math.pi / (2.0 * K)), 5),
                    "iters": e["iters"], "gp_runtime_sec": e["gp_runtime_sec"],
                    "ms_per_iter": e["ms_per_iter"],
                    "lg_metrics": e["lg_metrics"], "gp_metrics": e["gp_metrics"],
                }
                print(
                    f"  {cname} K={K:2d} | LG HPWL={e['lg_metrics']['HPWL']/1e6:.3f}M "
                    f"Steiner={e['lg_metrics']['RSMT']/1e6:.3f}M OctMST={e['lg_metrics']['OctMST']/1e6:.3f}M "
                    f"EMST={e['lg_metrics']['EuclidMST']/1e6:.3f}M"
                )

        print("\n[3/4] Running Fixed-I/O Boundary Perturbation Test (0, 22.5, 45 deg, seed=42) on ibm01...")
        c_ibm01 = parse_bookshelf(str(ROOT / "benchmarks/ibm01"), "ibm01")
        for ang in (0.0, 22.5, 45.0):
            c_rot = rotate_circuit_terminals(c_ibm01, ang)
            rotation_results[str(ang)] = {}
            for mode in ("hpwl", "atg4", "atg8"):
                if ang == 0.0 and mode in main_results_s42.get("ibm01", {}):
                    gp = main_results_s42["ibm01"][mode]["gp_metrics"]
                    lg = main_results_s42["ibm01"][mode]["lg_metrics"]
                else:
                    r = run_atg_place(c_rot, mode=mode, max_iters=700, target_overflow=0.06, target_density=1.0, seed=42, deterministic=True)
                    assert r["legality"]["is_strictly_legal"]
                    gp, lg = r["gp_metrics"], r["lg_metrics"]
                rotation_results[str(ang)][mode] = {
                    "GP_HPWL": gp["HPWL"], "GP_OctATG": gp["OctATG_WL"], "GP_ATG16": gp["ATG16_Euclid_WL"],
                    "LG_Steiner_Est": lg["RSMT"], "LG_OctMST": lg["OctMST"], "LG_EMST": lg["EuclidMST"],
                }
                print(f"  rot={ang:4.1f}deg {mode:6s} | LG_EMST={lg['EuclidMST']/1e6:.3f}M LG_OctMST={lg['OctMST']/1e6:.3f}M")

    # Save master JSON & visual snapshots
    payload = {
        "device": gpu_name,
        "pytorch_version": torch.__version__,
        "deterministic_cuda": True,
        "seeds": args.seeds,
        "total_wall_sec": round(time.perf_counter() - t_all, 2),
        "circuits": circuit_stats,
        "ibm10_audit": ibm10_audit,
        "all_runs": all_runs,
        "main_results_seed42": main_results_s42,
        "k_ablation": k_ablation,
        "rotation_results": rotation_results,
    }
    (res_dir / "ibm_benchmark_results.json").write_text(
        json.dumps(payload, indent=2, default=lambda o: o.item() if hasattr(o, "item") else str(o)),
        encoding="utf-8",
    )
    np.savez_compressed(res_dir / "ibm_visual_snapshots.npz", **visual_snapshots)
    print(f"\n[4/4] Saved 120-layout placement suite & diagnostics in {payload['total_wall_sec']:.1f}s.")


if __name__ == "__main__":
    main()
