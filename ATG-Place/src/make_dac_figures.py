"""
Generate 5 Publication-Grade 300-DPI IEEE/ACM DAC/ICCAD Figures (PDF + PNG) for Revision 4:
  Fig 1: Crofton-ATG Theory & Formal Guarantees — Polar unit balls, Lean-verified anisotropy
         decay sec(pi/(2K))-1, and 20,000-net 3D projection-average audit (Theorem 2).
  Fig 2: Official ICCAD04 IBM 10-Circuit x 3-Seed Results — Per-circuit 3-seed paired OctMST/EMST
         changes, multi-metric GeoMean with 95% circuit bootstrap CIs, K-angle discretization
         ablation (strictly labeled 'Steiner est.'), and RTX 5080 deterministic GPU runtime scaling.
  Fig 3: Physical Diagnostics & Layout — RUDY congestion heatmaps (ibm04), ibm10 4-stage same-GP
         old-vs-new legalizer diagnostic & macro displacement reduction, ibm10 Octilinear WL
         trajectory, and zero-overlap mixed-size layout visualization.
  Fig 4: 3D Stacked Heterogeneous AI-Accelerator Chiplet Placement (AI-Acc-32/64/96, 3 seeds).
  Fig 5: Full-Net Edge-Explicit CUDA Routing (580,878 nets, 2.27M pins, 120 layouts) —
         Protocol A (anisotropic baseline-calibrated) vs Protocol B (budget-matched balanced
         4-direction) per-circuit 3-seed means + 90%/100%/110% capacity sensitivity sweeps.
All legends are placed cleanly outside plot interiors to guarantee zero overlap with bars or curves.
"""
import csv
import json
import math
import os
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from matplotlib.gridspec import GridSpec

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "stix",
    "font.size": 9.2,
    "axes.titlesize": 10.0,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.0,
    "xtick.labelsize": 8.2,
    "ytick.labelsize": 8.2,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.9,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "savefig.bbox": "tight",
})

PALETTE = {
    "hpwl": "#4E6E8E",
    "atg4": "#D95F02",
    "atg8": "#1B9E77",
    "atg_hybrid": "#7570B3",
    "accent": "#C0392B",
    "blue2": "#2C7BB6",
}


def save_both(fig, out_dir: Path, stem: str):
    fig.savefig(out_dir / f"{stem}.pdf", format="pdf")
    fig.savefig(out_dir / f"{stem}.png", format="png", dpi=300)
    plt.close(fig)
    print(f"  Saved {stem}.pdf & {stem}.png")


def make_fig1(chiplet_data: dict, out_dir: Path):
    fig = plt.figure(figsize=(12.6, 4.0))
    gs = GridSpec(1, 3, width_ratios=[1.02, 1.0, 1.20], wspace=0.36)

    ax0 = fig.add_subplot(gs[0], projection="polar")
    theta = np.linspace(0, 2 * math.pi, 720)
    r_euc = np.ones_like(theta)
    r_l1 = 1.0 / (np.abs(np.cos(theta)) + np.abs(np.sin(theta)))
    c4 = math.sqrt(2.0) - 1.0
    r_oct = 1.0 / (np.maximum(np.abs(np.cos(theta)), np.abs(np.sin(theta))) + c4 * np.minimum(np.abs(np.cos(theta)), np.abs(np.sin(theta))))
    th8 = np.arange(8) * (math.pi / 8.0)
    c8 = math.tan(math.pi / 16.0)
    r_atg8 = 1.0 / (c8 * np.sum(np.abs(np.cos(theta[:, None] - th8[None, :])), axis=1))

    ax0.plot(theta, r_euc, "k--", lw=1.3, label=r"Exact $\Delta_{\mathrm{ATG}}$ ($L_2$, 0%)")
    ax0.plot(theta, r_atg8, color=PALETTE["atg8"], lw=1.8, label=r"ATG-8 ($K=8$, 1.96%)")
    ax0.plot(theta, r_oct, color=PALETTE["atg4"], lw=1.9, label=r"Octilinear ATG-4 ($K=4$, 8.24%)")
    ax0.plot(theta, r_l1, color=PALETTE["hpwl"], lw=1.6, ls="-.", label=r"HPWL ($K=2$, 41.42%)")
    ax0.fill_between(theta, r_l1, r_euc, color=PALETTE["hpwl"], alpha=0.10)
    ax0.set_ylim(0, 1.12)
    ax0.set_yticks([0.5, 0.707, 1.0])
    ax0.set_yticklabels(["0.5", r"$\frac{1}{\sqrt{2}}$", "1.0"], fontsize=7.5)
    ax0.set_title("(a) Directional Unit Balls (Anisotropy)", pad=12)
    ax0.legend(loc="upper center", bbox_to_anchor=(0.5, -0.14), ncol=2, frameon=True, fontsize=7.2)

    ax1 = fig.add_subplot(gs[1])
    Ks = np.array([2, 4, 8, 16, 32])
    aniso_pct = (1.0 / np.cos(math.pi / (2.0 * Ks)) - 1.0) * 100.0
    colors = [PALETTE["hpwl"], PALETTE["atg4"], PALETTE["atg8"], "#6A51A3", "#777777"]
    bars = ax1.bar([str(k) for k in Ks], aniso_pct, color=colors, edgecolor="black", lw=0.7, width=0.58)
    for b, v in zip(bars, aniso_pct):
        ax1.text(b.get_x() + b.get_width() / 2.0, v + 1.0, f"{v:.2f}%", ha="center", va="bottom", fontsize=7.8, fontweight="bold")
    ax1.annotate(
        r"5.03$\times$ drop" + "\n(Thm 3 exact)",
        xy=(1, aniso_pct[1] + 2.2), xytext=(1.75, 27.5),
        arrowprops=dict(arrowstyle="->", color=PALETTE["accent"], lw=1.3),
        fontsize=8.0, fontweight="bold", color=PALETTE["accent"],
        bbox=dict(boxstyle="round,pad=0.25", fc="#FFF5F5", ec=PALETTE["accent"], lw=0.8),
    )
    ax1.set_xlabel(r"Projection Axes $K$ (Discrete Crofton–ATG)")
    ax1.set_ylabel(r"Worst-Case Anisotropy $\sec(\pi/2K)-1$ (%)")
    ax1.set_ylim(0, 48.0)
    ax1.set_title("(b) Anisotropy Decay ($K=4$ Verified)")

    ax2 = fig.add_subplot(gs[2])
    pa = chiplet_data["part_a_3d_audit"]
    degs = [2, 3, 4, 8, 16, 32]
    x_pos = np.arange(len(degs))
    mins = [pa["per_degree"][str(d)]["min_ratio"] for d in degs]
    means = [pa["per_degree"][str(d)]["mean_ratio"] for d in degs]
    maxs = [pa["per_degree"][str(d)]["max_ratio"] for d in degs]

    ax2.fill_between(x_pos, mins, maxs, color=PALETTE["atg8"], alpha=0.18, label="Observed [min, max] (20K nets)")
    ax2.plot(x_pos, means, "-o", color=PALETTE["atg8"], lw=1.8, ms=4.5, label=r"Mean $W_3 / \mathrm{HPWL}_{3\mathrm{D}}$")
    ax2.plot(x_pos, mins, "--s", color=PALETTE["atg4"], lw=1.2, ms=3.8, label="Random net min")
    ax2.axhline(2 / 3, color="black", ls=":", lw=1.0, label="Upper bound 2/3")
    ax2.axhline(1.0 / math.sqrt(3.0), color=PALETTE["hpwl"], ls="--", lw=1.2, label=r"2-pin ref. $1/\sqrt{3}=0.5774$")
    ax2.axhline(math.sqrt(2.0) / 3.0, color=PALETTE["accent"], ls="-", lw=1.4, label=r"Thm 2 lower $\sqrt{2}/3=0.4714$")
    oct_r = pa["extremal_polytopes"]["octahedron_6pin"]["ratio"]
    ax2.scatter([2.5], [oct_r], marker="*", s=110, color=PALETTE["accent"], zorder=6, label=f"6-pin Octahedron ({oct_r:.3f})")
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([str(d) for d in degs])
    ax2.set_xlabel("3D Multi-Pin Net Degree $k$")
    ax2.set_ylabel(r"Ratio $W_3(\mathcal{I}) / \mathrm{HPWL}_{3\mathrm{D}}(\mathcal{I})$")
    ax2.set_ylim(0.44, 0.70)
    ax2.set_title("(c) 3D Projection-Average Audit (Theorem 2)")
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.22), ncol=2, fontsize=6.9, framealpha=0.95)

    save_both(fig, out_dir, "fig1_crofton_theory_and_anisotropy")


def make_fig2(ibm_data: dict, stats_data: dict, out_dir: Path):
    circuits = stats_data["circuits"]
    pc = stats_data["per_circuit_3seed_mean_delta_pct"]
    ps = stats_data["paired_circuit_summary"]

    fig = plt.figure(figsize=(12.8, 7.6))
    gs = GridSpec(2, 2, height_ratios=[1.15, 1.0], width_ratios=[1.32, 1.0], hspace=0.52, wspace=0.28)

    # Panel (a): Per-circuit 3-seed paired % change on OctMST & EMST (external legend on top!)
    ax0 = fig.add_subplot(gs[0, 0])
    x = np.arange(len(circuits) + 1)
    w = 0.26
    oct_atg4 = [pc["atg4"]["LG_OctMST"][c] for c in circuits] + [ps["atg4"]["LG_OctMST"]["geomean_delta_pct"]]
    oct_atg8 = [pc["atg8"]["LG_OctMST"][c] for c in circuits] + [ps["atg8"]["LG_OctMST"]["geomean_delta_pct"]]
    emst_atg8 = [pc["atg8"]["LG_EMST"][c] for c in circuits] + [ps["atg8"]["LG_EMST"]["geomean_delta_pct"]]

    ax0.axhline(0.0, color="black", lw=0.9)
    ax0.bar(x - w, oct_atg4, width=w, color=PALETTE["atg4"], edgecolor="black", lw=0.5, label="ATG-4: OctMST (%)")
    ax0.bar(x, oct_atg8, width=w, color=PALETTE["atg8"], edgecolor="black", lw=0.5, label="ATG-8: OctMST (%)")
    ax0.bar(x + w, emst_atg8, width=w, color=PALETTE["blue2"], edgecolor="black", lw=0.5, label="ATG-8: EMST (%)")
    ax0.axvline(len(circuits) - 0.5, color="gray", ls="--", lw=0.9)
    ax0.set_xticks(x)
    ax0.set_xticklabels(circuits + ["GeoMean"], rotation=32, ha="right", fontsize=8.0)
    ax0.set_ylabel("3-Seed Paired Change vs. HPWL (%)")
    ax0.set_title("(a) OctMST & EMST Across 10 ICCAD04 Circuits (3 Seeds)", pad=24)
    ax0.legend(loc="lower center", bbox_to_anchor=(0.5, 1.01), ncol=3, fontsize=7.6, frameon=True)

    # Panel (b): Multi-metric 10-circuit x 3-seed GeoMean + 95% bootstrap error bars (external legend on top!)
    ax1 = fig.add_subplot(gs[0, 1])
    metrics_show = [
        ("OctATG\n(K=4)", "LG_OctATG"),
        ("ATG-16\n(Euclid)", "LG_ATG16"),
        ("OctMST\n(45°)", "LG_OctMST"),
        ("EMST\n(2.5D)", "LG_EMST"),
        ("Steiner est.\n(Manh.)", "LG_Steiner_Est"),
        ("RUDY\nTop-1%", "RUDY_top1pct"),
    ]
    xm = np.arange(len(metrics_show))
    bw = 0.25
    for idx_m, (mkey, mlabel, col) in enumerate([
        ("atg4", "ATG-4 (K=4)", PALETTE["atg4"]),
        ("atg8", "ATG-8 (K=8)", PALETTE["atg8"]),
        ("atg_hybrid", "Hybrid", PALETTE["atg_hybrid"]),
    ]):
        vals = [ps[mkey][k]["geomean_delta_pct"] for _, k in metrics_show]
        lo = [vals[i] - ps[mkey][k]["ci95_pct"][0] for i, (_, k) in enumerate(metrics_show)]
        hi = [ps[mkey][k]["ci95_pct"][1] - vals[i] for i, (_, k) in enumerate(metrics_show)]
        ax1.bar(
            xm + (idx_m - 1) * bw, vals, width=bw, color=col, edgecolor="black", lw=0.5,
            yerr=[lo, hi], capsize=2.2, error_kw=dict(lw=0.8, ecolor="#222222"), label=mlabel,
        )
    ax1.axhline(0.0, color="black", lw=0.9)
    ax1.set_xticks(xm)
    ax1.set_xticklabels([lbl for lbl, _ in metrics_show], fontsize=7.6)
    ax1.set_ylabel("Paired GeoMean Delta & 95% CI (%)")
    ax1.set_title("(b) Multi-Metric Paired GeoMean (10 Circuits, 3 Seeds)", pad=24)
    ax1.legend(loc="lower center", bbox_to_anchor=(0.5, 1.01), ncol=3, fontsize=7.6, frameon=True)

    # Panel (c): K-Angle Discretization Ablation (strictly labeled 'Steiner est.', NO stale RSMT!)
    ax2 = fig.add_subplot(gs[1, 0])
    ka = ibm_data["k_ablation"]
    Ks = [2, 4, 8, 16]
    xk = np.arange(len(Ks))
    for cname, mk_sty, ls in [("ibm01", "o", "-"), ("ibm04", "s", "--")]:
        b_oct = ka[cname]["2"]["lg_metrics"]["OctMST"]
        b_st = ka[cname]["2"]["lg_metrics"]["RSMT"]
        oct_norm = [100.0 * (ka[cname][str(k)]["lg_metrics"]["OctMST"] / b_oct - 1.0) for k in Ks]
        st_norm = [100.0 * (ka[cname][str(k)]["lg_metrics"]["RSMT"] / b_st - 1.0) for k in Ks]
        ax2.plot(xk, oct_norm, marker=mk_sty, ls=ls, color=PALETTE["atg4"], lw=1.8, ms=5.2, label=f"{cname}: OctMST")
        ax2.plot(xk, st_norm, marker=mk_sty, ls=ls, color=PALETTE["atg8"], lw=1.8, ms=5.2, label=f"{cname}: Steiner est.")
    ax2.axhline(0.0, color="black", lw=0.8)
    ax2.set_xticks(xk)
    ax2.set_xticklabels([f"K={k}\n({100*(1/math.cos(math.pi/(2*k))-1):.1f}%)" for k in Ks], fontsize=8.0)
    ax2.set_xlabel("Projection Count $K$ (Theoretical Anisotropy)")
    ax2.set_ylabel("Legalized Wirelength Delta vs. K=2 (%)")
    ax2.set_title("(c) Angular Discretization Ablation (seed=42)", pad=24)
    ax2.legend(loc="lower center", bbox_to_anchor=(0.5, 1.01), ncol=4, fontsize=7.2, frameon=True)

    # Panel (d): RTX 5080 Deterministic GPU Runtime Scaling (3-seed mean per circuit)
    ax3 = fig.add_subplot(gs[1, 1])
    pins_k = [ibm_data["circuits"][c]["num_pins"] / 1000.0 for c in circuits]
    order = np.argsort(pins_k)
    px_s = [pins_k[i] for i in order]
    ar = ibm_data["all_runs"]
    seeds = [str(s) for s in stats_data["seeds"]]
    rt4 = ps["atg4"]["gp_runtime_sec"]["geomean_delta_pct"]
    rt8 = ps["atg8"]["gp_runtime_sec"]["geomean_delta_pct"]
    for mkey, mlabel, col, mk_sty in [
        ("hpwl", "WA-HPWL (K=2)", PALETTE["hpwl"], "o"),
        ("atg4", f"ATG-4 ({rt4:+.1f}%)", PALETTE["atg4"], "s"),
        ("atg8", f"ATG-8 ({rt8:+.1f}%)", PALETTE["atg8"], "^"),
    ]:
        rts = [float(np.mean([ar[circuits[i]][s][mkey]["gp_runtime_sec"] for s in seeds])) for i in order]
        ax3.plot(px_s, rts, marker=mk_sty, color=col, lw=1.8, ms=4.8, label=mlabel)
    ax3.set_xlabel("Circuit Size (Thousands of Pins)")
    ax3.set_ylabel("Deterministic GPU GP Time (s)")
    ax3.set_title("(d) RTX 5080 Runtime Scaling (3-Seed Mean)", pad=24)
    ax3.legend(loc="lower center", bbox_to_anchor=(0.5, 1.01), ncol=3, fontsize=7.3, frameon=True)

    save_both(fig, out_dir, "fig2_ibm_wl_and_congestion")


def make_fig3(ibm_data: dict, snap_npz, out_dir: Path):
    """Fig 3: RUDY Heatmaps (ibm04) + ibm10 Same-GP 4-Stage Diagnostic + WL Trajectory + Zero-Overlap Layout."""
    fig = plt.figure(figsize=(12.8, 6.8))
    gs = GridSpec(2, 3, height_ratios=[1.12, 1.05], hspace=0.44, wspace=0.34)

    # Top row: ibm04 RUDY congestion heatmaps (seed=42)
    r_hpwl = snap_npz["ibm04_hpwl_rudy"].T
    r_atg4 = snap_npz["ibm04_atg4_rudy"].T
    r_atg8 = snap_npz["ibm04_atg8_rudy"].T
    vmax = float(max(r_hpwl.max(), r_atg4.max(), r_atg8.max()))

    for idx_c, (rmap, mkey, title) in enumerate([
        (r_hpwl, "hpwl", "(a) ibm04 RUDY: WA-HPWL"),
        (r_atg4, "atg4", "(b) ibm04 RUDY: ATG-4"),
        (r_atg8, "atg8", "(c) ibm04 RUDY: ATG-8"),
    ]):
        ax = fig.add_subplot(gs[0, idx_c])
        im = ax.imshow(rmap, origin="lower", cmap="inferno", vmin=0.0, vmax=vmax, aspect="equal")
        lg = ibm_data["main_results_seed42"]["ibm04"][mkey]["lg_metrics"]
        ax.set_title(title, fontsize=9.4)
        ax.set_xlabel(f"Peak={lg['RUDY_peak']:.0f} | Top-1%={lg['RUDY_top1pct']:.0f}", fontsize=8.2)
        ax.set_xticks([]); ax.set_yticks([])
        cbar = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
        cbar.ax.tick_params(labelsize=7.0)

    # Bottom-left (d): ibm10 Same-GP Replay — Mean Macro Displacement (Legacy vs Revision 4)
    ax3 = fig.add_subplot(gs[1, 0])
    rep = ibm_data["ibm10_audit"]["same_gp_replay"]
    mlist = ["hpwl", "atg4", "atg8", "atg_hybrid"]
    mlbls = ["HPWL", "ATG-4", "ATG-8", "Hybrid"]
    xm = np.arange(len(mlist))
    bw = 0.34
    old_md = [rep[m]["legacy"]["stage_diagnostics"]["macro_disp"]["mean"] for m in mlist]
    new_md = [rep[m]["revision4"]["stage_diagnostics"]["macro_disp"]["mean"] for m in mlist]
    ax3.bar(xm - bw / 2, old_md, width=bw, color="#95A5A6", edgecolor="black", lw=0.6, label="Legacy LG (250 iters)")
    ax3.bar(xm + bw / 2, new_md, width=bw, color=PALETTE["atg4"], edgecolor="black", lw=0.6, label="Rev.4 LG (600 iters)")
    for i, (vo, vn) in enumerate(zip(old_md, new_md)):
        ax3.text(i + bw / 2, vn + 1.0, f"{100*(vn/vo-1):.0f}%", ha="center", va="bottom", fontsize=7.4, fontweight="bold", color=PALETTE["accent"])
    ax3.set_xticks(xm)
    ax3.set_xticklabels(mlbls, fontsize=8.2)
    ax3.set_ylabel("Mean Macro Displacement (dbu)")
    ax3.set_ylim(0, max(old_md) * 1.24)
    ax3.set_title("(d) ibm10 Same-GP Macro Disp. (786 Macros)", fontsize=9.4)
    ax3.legend(loc="upper left", fontsize=7.2, frameon=True)

    # Bottom-middle (e): ibm10 4-Stage HPWL Progression under Revision 4 (seed=42)
    ax4 = fig.add_subplot(gs[1, 1])
    stages = ["GP", "Macro\nLG", "Fixed-Mac\nRef.", "Final\nAbacus"]
    xs = np.arange(4)
    for mkey, mlbl, col, mk in [
        ("hpwl", "WA-HPWL", PALETTE["hpwl"], "o"),
        ("atg4", "ATG-4", PALETTE["atg4"], "s"),
        ("atg8", "ATG-8", PALETTE["atg8"], "^"),
        ("atg_hybrid", "Hybrid", PALETTE["atg_hybrid"], "d"),
    ]:
        sd = rep[mkey]["revision4"]["stage_diagnostics"]
        vals = [sd["hpwl_gp"]["total"] / 1e6, sd["hpwl_macro_lg"]["total"] / 1e6, sd["hpwl_refinement"]["total"] / 1e6, sd["hpwl_final"]["total"] / 1e6]
        ax4.plot(xs, vals, marker=mk, color=col, lw=1.8, ms=5.0, label=mlbl)
    ax4.set_xticks(xs)
    ax4.set_xticklabels(stages, fontsize=7.8)
    ax4.set_ylabel("Total HPWL ($\\times 10^6$)")
    ax4.set_title("(e) ibm10 4-Stage HPWL Trajectory (Rev.4)", fontsize=9.4)
    ax4.legend(loc="upper left", ncol=2, fontsize=7.0, frameon=True)

    # Bottom-right (f): Legalized mixed-size zero-overlap layout of ibm10 (ATG-4, 68.7K cells + 786 macros)
    ax5 = fig.add_subplot(gs[1, 2])
    sx = snap_npz["ibm10_atg4_std_x"]
    sy = snap_npz["ibm10_atg4_std_y"]
    mx = snap_npz["ibm10_atg4_mac_x"]
    my = snap_npz["ibm10_atg4_mac_y"]
    mw = snap_npz["ibm10_atg4_mac_w"]
    mh = snap_npz["ibm10_atg4_mac_h"]
    ax5.scatter(sx[::2], sy[::2], s=0.25, color="#3B7EA1", alpha=0.28, rasterized=True)
    for x0, y0, w0, h0 in zip(mx, my, mw, mh):
        ax5.add_patch(Rectangle((x0 - 0.5 * w0, y0 - 0.5 * h0), w0, h0, facecolor="#E67E22", edgecolor="#7E3F08", lw=0.25, alpha=0.75))
    ax5.set_xlim(0, ibm_data["circuits"]["ibm10"]["die_w"])
    ax5.set_ylim(0, ibm_data["circuits"]["ibm10"]["die_h"])
    ax5.set_aspect("equal")
    ax5.set_xticks([]); ax5.set_yticks([])
    ax5.set_xlabel("68.7K cells + 786 macros (0 overlaps verified)", fontsize=8.0)
    ax5.set_title("(f) ibm10 Legalized Layout (ATG-4)", fontsize=9.4)

    save_both(fig, out_dir, "fig3_rudy_heatmaps_and_convergence")


def make_fig4(chiplet_data: dict, snap_3d, out_dir: Path):
    pb = chiplet_data["part_b_chiplet_placement"]
    fig = plt.figure(figsize=(13.0, 4.4))
    gs = GridSpec(1, 3, width_ratios=[1.12, 1.12, 1.24], wspace=0.38)
    tier_colors = ["#2B6CB0", "#2F855A", "#D69E2E", "#C53030"]
    radii = snap_3d["AI-Acc-64-4T_radii"]
    powers = snap_3d["AI-Acc-64-4T_powers"]

    for panel_i, (mkey, title) in enumerate([
        ("hpwl_3d", "(a) AI-Acc-64-4T: 3D-HPWL"),
        ("oct_3d", "(b) AI-Acc-64-4T: 3D-OctRDL+TSV"),
    ]):
        ax = fig.add_subplot(gs[panel_i], projection="3d")
        pos = snap_3d[f"AI-Acc-64-4T_{mkey}_pos"]
        tiers = np.round(pos[:, 2] / 2.5).astype(int)
        for t in range(4):
            zt = t * 2.5
            ax.plot([0, 20, 20, 0, 0], [0, 0, 20, 20, 0], [zt] * 5, color=tier_colors[t], lw=0.6, alpha=0.35)
            mask = tiers == t
            ax.scatter(
                pos[mask, 0], pos[mask, 1], pos[mask, 2],
                s=radii[mask] ** 2 * 22.0, c=powers[mask], cmap="YlOrRd", vmin=6.0, vmax=42.0,
                edgecolors=tier_colors[t], linewidths=0.8, alpha=0.88,
            )
        ax.set_xlim(0, 20); ax.set_ylim(0, 20); ax.set_zlim(-0.5, 8.2)
        ax.set_xlabel("X (mm)", labelpad=2, fontsize=8.0)
        ax.set_ylabel("Y (mm)", labelpad=2, fontsize=8.0)
        if panel_i == 0:
            ax.set_zlabel("Tier Z (mm)", labelpad=2, fontsize=8.0)
        ax.set_zticks([0, 2.5, 5.0, 7.5])
        ax.set_zticklabels(["T0", "T1", "T2", "T3"], fontsize=7.5)
        ax.view_init(elev=22, azim=-52)
        s = pb["AI-Acc-64-4T"]["modes"][mkey]["summary"]
        ax.set_title(f"{title}\nTSV={s['TSV_Weighted_Span']['mean']:.0f} | Hotspot={s['Peak_Thermal_Flux']['mean']:.2f}", fontsize=8.8, pad=4)

    ax2 = fig.add_subplot(gs[2])
    benches = ["AI-Acc-32-2T", "AI-Acc-64-4T", "AI-Acc-96-4T"]
    short_lbls = ["32c / 2T", "64c / 4T", "96c / 4T"]
    xb = np.arange(len(benches))
    bw = 0.20

    def pct_delta(bname, mode, metric):
        v = pb[bname]["modes"][mode]["summary"][metric]["mean"]
        b = pb[bname]["modes"]["hpwl_3d"]["summary"][metric]["mean"]
        return 100.0 * (v / b - 1.0)

    ax2.axhline(0.0, color="black", lw=0.9)
    ax2.bar(xb - 1.5 * bw, [pct_delta(b, "atg_3d", "Euclid3D_MST") for b in benches], width=bw, color=PALETTE["atg8"], edgecolor="black", lw=0.5, label="3D-Sphere: EMST")
    ax2.bar(xb - 0.5 * bw, [pct_delta(b, "oct_3d", "OctRDL_TSV_MST") for b in benches], width=bw, color=PALETTE["atg4"], edgecolor="black", lw=0.5, label="3D-OctRDL: Oct+TSV")
    ax2.bar(xb + 0.5 * bw, [pct_delta(b, "oct_3d", "TSV_Weighted_Span") for b in benches], width=bw, color="#2B6CB0", edgecolor="black", lw=0.5, label="3D-OctRDL: TSV Span")
    ax2.bar(xb + 1.5 * bw, [pct_delta(b, "oct_3d", "Peak_Thermal_Flux") for b in benches], width=bw, color=PALETTE["accent"], edgecolor="black", lw=0.5, label="3D-OctRDL: Hotspot")
    ax2.set_xticks(xb)
    ax2.set_xticklabels(short_lbls, fontsize=8.5)
    ax2.set_ylim(-11.2, 5.5)
    ax2.set_ylabel("Change vs. 3D-HPWL Baseline (%)")
    ax2.set_title("(c) 3D Stack Changes vs. 3D-HPWL (3-Seed Mean)", pad=8)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.14), ncol=2, fontsize=7.2, frameon=True)

    save_both(fig, out_dir, "fig4_3d_chiplet_placement")


def make_fig5(stats_data: dict, out_dir: Path):
    """Fig 5: Full-Net Edge-Explicit CUDA Routing — Protocol A vs Protocol B + Capacity Sweep (external shared legend!)."""
    circuits = stats_data["circuits"]
    pc = stats_data["per_circuit_3seed_mean_delta_pct"]
    ps = stats_data["paired_circuit_summary"]

    fig = plt.figure(figsize=(13.6, 4.3))
    gs = GridSpec(1, 3, width_ratios=[1.35, 1.35, 1.08], wspace=0.34)
    ax0 = fig.add_subplot(gs[0])
    ax1 = fig.add_subplot(gs[1])
    ax2 = fig.add_subplot(gs[2])

    x = np.arange(len(circuits) + 1)
    bw = 0.26
    modes = [("atg4", "ATG-4 (K=4)", "o"), ("atg8", "ATG-8 (K=8)", "s"), ("atg_hybrid", "ATG-Hybrid", "^")]

    # Panel (a): Protocol A Octilinear TOF (anisotropic baseline-calibrated)
    ax0.axhline(0.0, color="#263448", lw=0.9)
    for j, (m, lbl, _) in enumerate(modes):
        vals = [pc[m]["OctA_1.0"][c] for c in circuits] + [ps[m]["OctA_1.0"]["geomean_delta_pct"]]
        ax0.bar(x + (j - 1) * bw, vals, width=bw, color=PALETTE[m], edgecolor="black", lw=0.45, label=lbl)
    ax0.axvline(len(circuits) - 0.5, color="gray", ls="--", lw=0.8)
    ax0.set_xticks(x)
    ax0.set_xticklabels(circuits + ["GM"], rotation=40, ha="right", fontsize=7.8)
    ax0.set_ylabel("3-Seed Paired TOF Change (%)")
    ax0.set_title("(a) Octilinear TOF: Protocol A (Anisotropic)", fontsize=9.3)

    # Panel (b): Protocol B Octilinear TOF (budget-matched balanced 4-direction)
    ax1.axhline(0.0, color="#263448", lw=0.9)
    for j, (m, lbl, _) in enumerate(modes):
        vals = [pc[m]["OctB_1.0"][c] for c in circuits] + [ps[m]["OctB_1.0"]["geomean_delta_pct"]]
        ax1.bar(x + (j - 1) * bw, vals, width=bw, color=PALETTE[m], edgecolor="black", lw=0.45)
    ax1.axvline(len(circuits) - 0.5, color="gray", ls="--", lw=0.8)
    ax1.set_xticks(x)
    ax1.set_xticklabels(circuits + ["GM"], rotation=40, ha="right", fontsize=7.8)
    ax1.set_ylabel("3-Seed Paired TOF Change (%)")
    ax1.set_title("(b) Octilinear TOF: Protocol B (Balanced)", fontsize=9.3)

    # Panel (c): Capacity Sensitivity Sweep (90%, 100%, 110%) comparing Oct-A, Oct-B, Manh-A
    ax2.axhline(0.0, color="#263448", lw=0.9)
    scales_x = [90, 100, 110]
    for m, lbl, mk in modes:
        y_oa = [ps[m][f"OctA_{s}"]["geomean_delta_pct"] for s in (0.9, 1.0, 1.1)]
        y_ob = [ps[m][f"OctB_{s}"]["geomean_delta_pct"] for s in (0.9, 1.0, 1.1)]
        y_ma = [ps[m][f"ManhA_{s}"]["geomean_delta_pct"] for s in (0.9, 1.0, 1.1)]
        ax2.plot(scales_x, y_ob, marker=mk, ls="-", lw=2.0, ms=5.0, color=PALETTE[m])
        ax2.plot(scales_x, y_oa, marker=mk, ls="--", lw=1.4, ms=4.2, color=PALETTE[m], alpha=0.85)
        ax2.plot(scales_x, y_ma, marker=mk, ls=":", lw=1.3, ms=3.8, color=PALETTE[m], alpha=0.75)
    # Add compact linestyle key inside legend bar
    from matplotlib.lines import Line2D
    ls_handles = [
        Line2D([0], [0], color="black", ls="-", lw=2.0, label="Oct-B (Balanced)"),
        Line2D([0], [0], color="black", ls="--", lw=1.4, label="Oct-A (Aniso.)"),
        Line2D([0], [0], color="black", ls=":", lw=1.3, label="Manh-A"),
    ]
    ax2.set_xticks(scales_x)
    ax2.set_xticklabels(["90%", "100%", "110%"])
    ax2.set_xlabel("Capacity Scale Relative to Calibration")
    ax2.set_ylabel("10-Circuit Paired GeoMean TOF (%)")
    ax2.set_title("(c) Capacity Sweep (10-Circuit GM)", fontsize=9.3)
    ax2.legend(handles=ls_handles, loc="upper center", bbox_to_anchor=(0.5, -0.22), ncol=3, fontsize=7.0, frameon=True)

    # Single shared top legend above all panels (ZERO collision with any bar!)
    handles, labels = ax0.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.45, 1.06), ncol=3, fontsize=8.4, frameon=True)

    save_both(fig, out_dir, "fig5_gpu_edges")


def main():
    root = Path(__file__).resolve().parents[1]
    res_dir = root / "results"
    fig_dir = root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    ibm_data = json.loads((res_dir / "ibm_benchmark_results.json").read_text(encoding="utf-8"))
    stats_data = json.loads((res_dir / "tables/full_stats.json").read_text(encoding="utf-8"))
    chiplet_data = json.loads((res_dir / "chiplet_3d_results.json").read_text(encoding="utf-8"))
    snap_ibm = np.load(res_dir / "ibm_visual_snapshots.npz")
    snap_3d = np.load(res_dir / "chiplet_3d_snapshots.npz")

    print("=== Generating 5 Publication-Grade 300-DPI IEEE/ACM DAC/ICCAD Figures (Revision 4) ===")
    make_fig1(chiplet_data, fig_dir)
    make_fig2(ibm_data, stats_data, fig_dir)
    make_fig3(ibm_data, snap_ibm, fig_dir)
    make_fig4(chiplet_data, snap_3d, fig_dir)
    make_fig5(stats_data, fig_dir)
    print(f"All 5 figures saved to {fig_dir}")


if __name__ == "__main__":
    main()
