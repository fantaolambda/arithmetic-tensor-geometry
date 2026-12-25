"""
ATG-Place Revision 4 Statistics & Table Joiner.

Joins `results/tables/placement_summary.csv` and `results/routing/gpu_edges.csv` on the exact unique key
`(circuit, seed, mode)` into `results/tables/full.csv`, and computes:
  - Per-circuit 3-seed paired log-ratio aggregation:
        z_i = (1/S) * sum_s log(X_{i,s,m} / X_{i,s,HPWL})
  - 10-circuit equal-weight geometric mean change:
        100 * (exp(mean_i z_i) - 1)
  - 10,000-resample paired-circuit bootstrap 95% confidence intervals (resampling 10 circuits, NEVER 30 pairs!).
  - Exact circuit & total pin/net/macro counts verification (560,380 / 3,594 / 580,878 / 2,274,932).
  - Writes `results/tables/full.csv`, `results/tables/bootstrap.json`, and `results/tables/full_stats.json`.
"""
import csv
import json
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
RES = ROOT / "results"
TABLES = RES / "tables"
ROUTING = RES / "routing"

MODES = ["hpwl", "atg4", "atg8", "atg_hybrid"]


def main():
    p_rows = list(csv.DictReader((TABLES / "placement_summary.csv").open(encoding="utf-8")))
    r_rows = list(csv.DictReader((ROUTING / "gpu_edges.csv").open(encoding="utf-8")))

    # Index routing rows by (circuit, seed, mode, fabric, protocol, scale)
    rmap = {}
    for r in r_rows:
        key = (r["circuit"], int(r["seed"]), r["mode"], r["fabric"], r["protocol"], float(r["scale"]))
        assert key not in rmap, f"Duplicate routing key {key}"
        rmap[key] = r

    # Join into tables/full.csv (120 rows, one per (circuit, seed, mode))
    full_rows = []
    for p in p_rows:
        c = p["circuit"]
        s = int(p["seed"])
        m = p["mode"]
        row = dict(p)
        for fab, proto, scales, prefix in (
            ("Manh", "A", (0.9, 1.0, 1.1), "ManhA"),
            ("Oct", "A", (0.9, 1.0, 1.1), "OctA"),
            ("Oct", "B", (0.9, 1.0, 1.1), "OctB"),
            ("Oct", "B07", (0.9, 1.0, 1.1), "OctB07"),
            ("Oct", "C", (1.0,), "OctC"),
        ):
            for sc in scales:
                rr = rmap[(c, s, m, fab, proto, sc)]
                row[f"{prefix}_{sc}"] = rr["tof"]
                if sc == 1.0:
                    row[f"{prefix}_mof"] = rr["mof"]
                    row[f"{prefix}_ov_edges"] = rr["overflowing_edges"]
                    row[f"{prefix}_edges"] = rr["edges"]
                    row[f"{prefix}_Q"] = rr["Q_trunk"]
                    row[f"{prefix}_tof_H"] = rr["tof_H"]
                    row[f"{prefix}_tof_V"] = rr["tof_V"]
                    row[f"{prefix}_tof_D1"] = rr["tof_D1"]
                    row[f"{prefix}_tof_D2"] = rr["tof_D2"]
        full_rows.append(row)

    full_csv = TABLES / "full.csv"
    with full_csv.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(full_rows[0].keys()))
        w.writeheader()
        w.writerows(full_rows)

    # Verify benchmark totals directly from Bookshelf + JSON
    ibm_json = json.loads((RES / "ibm_benchmark_results.json").read_text(encoding="utf-8"))
    circs = sorted(ibm_json["circuits"].keys())
    seeds = sorted({int(r["seed"]) for r in full_rows})
    tot_mov = sum(ibm_json["circuits"][c]["num_movable"] for c in circs)
    tot_mac = sum(ibm_json["circuits"][c]["num_macros"] for c in circs)
    tot_nets = sum(ibm_json["circuits"][c]["num_nets"] for c in circs)
    tot_pins = sum(ibm_json["circuits"][c]["num_pins"] for c in circs)
    tot_ge4 = sum(ibm_json["circuits"][c]["num_deg_ge4"] for c in circs)
    print(f"Benchmark totals: mov={tot_mov:,}, mac={tot_mac:,}, nets={tot_nets:,}, pins={tot_pins:,}, ge4={tot_ge4:,}")
    if len(circs) == 10:
        assert (tot_mov, tot_mac, tot_nets, tot_pins) == (560380, 3594, 580878, 2274932)

    # Index full_rows by (circuit, seed, mode)
    fmap = {(r["circuit"], int(r["seed"]), r["mode"]): r for r in full_rows}

    metrics = [
        "gp_runtime_sec", "LG_HPWL", "LG_OctATG", "LG_ATG16",
        "LG_Steiner_Est", "LG_OctMST", "LG_EMST", "RUDY_top1pct",
        "ManhA_0.9", "ManhA_1.0", "ManhA_1.1", "ManhA_Q", "ManhA_edges",
        "OctA_0.9", "OctA_1.0", "OctA_1.1", "OctA_Q", "OctA_edges",
        "OctB_0.9", "OctB_1.0", "OctB_1.1",
        "OctB07_0.9", "OctB07_1.0", "OctB07_1.1",
        "OctC_1.0",
    ]

    # Paired-circuit 10,000-resample bootstrap (resampling circuit indices ONLY!)
    rng = np.random.default_rng(2026)
    boot_idx = rng.integers(0, len(circs), size=(10000, len(circs)))

    summary = {
        "circuits": circs,
        "seeds": seeds,
        "totals": {"movable": tot_mov, "macros": tot_mac, "nets": tot_nets, "pins": tot_pins, "deg_ge4": tot_ge4},
        "paired_circuit_summary": {},
        "per_circuit_3seed_mean_delta_pct": {},
        "per_seed_summary": {},
    }
    bootstrap_out = {}

    for m in MODES[1:]:
        summary["paired_circuit_summary"][m] = {}
        summary["per_circuit_3seed_mean_delta_pct"][m] = {}
        bootstrap_out[m] = {}
        for mk in metrics:
            # First aggregate 3 paired seeds inside each circuit: z_i = mean_s log(X_{i,s,m} / X_{i,s,hpwl})
            z_circ = []
            per_c_pct = {}
            wins_circuit = 0
            wins_pairs = 0
            for c in circs:
                logs_s = []
                for s in seeds:
                    vm = float(fmap[(c, s, m)][mk])
                    vb = float(fmap[(c, s, "hpwl")][mk])
                    lr = np.log(vm / vb)
                    logs_s.append(lr)
                    if vm < vb:
                        wins_pairs += 1
                zi = float(np.mean(logs_s))
                z_circ.append(zi)
                per_c_pct[c] = round(float(100.0 * np.expm1(zi)), 3)
                if zi < 0.0:
                    wins_circuit += 1
            z_arr = np.array(z_circ, dtype=np.float64)
            gm_pct = round(float(100.0 * np.expm1(z_arr.mean())), 3)
            ci = np.percentile(100.0 * np.expm1(z_arr[boot_idx].mean(axis=1)), [2.5, 97.5])
            ci_list = [round(float(ci[0]), 2), round(float(ci[1]), 2)]
            summary["paired_circuit_summary"][m][mk] = {
                "geomean_delta_pct": gm_pct,
                "ci95_pct": ci_list,
                "circuit_wins": wins_circuit,
                "circuit_total": len(circs),
                "pair_wins": wins_pairs,
                "pair_total": len(circs) * len(seeds),
            }
            summary["per_circuit_3seed_mean_delta_pct"][m][mk] = per_c_pct
            bootstrap_out[m][mk] = {"geomean_delta_pct": gm_pct, "ci95_pct": ci_list}

    # Also report per-seed 10-circuit geomean so seed stability is completely transparent
    for s in seeds:
        summary["per_seed_summary"][str(s)] = {}
        for m in MODES[1:]:
            summary["per_seed_summary"][str(s)][m] = {}
            for mk in ("LG_HPWL", "LG_OctMST", "LG_EMST", "ManhA_1.0", "OctA_1.0", "OctB_1.0", "OctB07_1.0", "OctC_1.0"):
                vals = [np.log(float(fmap[(c, s, m)][mk]) / float(fmap[(c, s, "hpwl")][mk])) for c in circs]
                summary["per_seed_summary"][str(s)][m][mk] = round(float(100.0 * np.expm1(np.mean(vals))), 2)

    # Direct paired ATG-4 vs ATG-8 comparison (10-circuit paired bootstrap, same RNG indices)
    direct_4v8 = {}
    for mk in metrics:
        z_circ = []
        wins_circuit = 0
        wins_pairs = 0
        for c in circs:
            logs_s = []
            for s in seeds:
                v4 = float(fmap[(c, s, "atg4")][mk])
                v8 = float(fmap[(c, s, "atg8")][mk])
                logs_s.append(np.log(v4 / v8))
                if v4 < v8:
                    wins_pairs += 1
            zi = float(np.mean(logs_s))
            z_circ.append(zi)
            if zi < 0.0:
                wins_circuit += 1
        z_arr = np.array(z_circ, dtype=np.float64)
        gm_pct = round(float(100.0 * np.expm1(z_arr.mean())), 3)
        ci = np.percentile(100.0 * np.expm1(z_arr[boot_idx].mean(axis=1)), [2.5, 97.5])
        direct_4v8[mk] = {
            "geomean_delta_pct": gm_pct,
            "ci95_pct": [round(float(ci[0]), 2), round(float(ci[1]), 2)],
            "ci95_excludes_zero": bool(ci[1] < 0.0 or ci[0] > 0.0),
            "circuit_wins": wins_circuit,
            "circuit_total": len(circs),
            "pair_wins": wins_pairs,
            "pair_total": len(circs) * len(seeds),
        }
    summary["atg4_vs_atg8_direct"] = direct_4v8
    bootstrap_out["atg4_vs_atg8_direct"] = {
        mk: {"geomean_delta_pct": v["geomean_delta_pct"], "ci95_pct": v["ci95_pct"]}
        for mk, v in direct_4v8.items()
    }

    (TABLES / "bootstrap.json").write_text(json.dumps(bootstrap_out, indent=2), encoding="utf-8")
    (TABLES / "full_stats.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print("\n=== Revision 4 Paired 10-Circuit x 3-Seed Geometric Mean Summary (95% Circuit Bootstrap CI) ===")
    for mk in ("LG_HPWL", "LG_EMST", "LG_OctMST", "LG_Steiner_Est", "RUDY_top1pct",
               "ManhA_1.0", "OctA_0.9", "OctA_1.0", "OctA_1.1",
               "OctB_0.9", "OctB_1.0", "OctB_1.1", "OctB07_1.0", "OctC_1.0", "OctA_Q", "OctA_edges"):
        parts = []
        for m in MODES[1:]:
            e = summary["paired_circuit_summary"][m][mk]
            parts.append(f"{m}={e['geomean_delta_pct']:+6.2f}% [{e['ci95_pct'][0]:+5.2f},{e['ci95_pct'][1]:+5.2f}] ({e['circuit_wins']}/10)")
        print(f"  {mk:15s} | " + " | ".join(parts))


if __name__ == "__main__":
    main()
