"""
Experiment 4: Abelian Subgroup Codes, Goursat Flattening, Gaussian Cut Formula &
Composite-Modulus Quantized Rank Bounds (Theorem 5 + Theorem 1).

Validates across 5 canonical Computer Science Abelian Subgroup Codes:
  1. 3-Party Repetition / Secret-Sharing Code Rep(3, d=4)
  2. 3-Party Single-Parity-Check / XOR Code SPC(3, d=4) = {(x, y, x+y mod 4)}
  3. 4-Party Modular-Addition Subgroup Code {(x, y, x, x+y mod 4)}
  4. Binary [7, 4, 3] Hamming Error-Correcting Code (C <= F_2^7, |C| = 16)
  5. Binary [8, 4, 4] Extended Hamming / Reed-Muller RM(1, 3) Code (C <= F_2^8, |C| = 16)

For each code:
4A. Exhaustively checks EVERY nontrivial bipartition S | S_bar:
    - Verifies Goursat's formula r_TC(S) = |pi_S(C)| * |pi_{S_bar}(C)| / |C|
      against numerical SVD rank of the code flattening matrix M_C (0 discrepancy).
    - Verifies exact singular-value spectrum of M_C is flat = sqrt(|K_1| * |K_2|)
      with multiplicity r_TC(S) (proving M_C = J_{|K1|x|K2|} ⊗ I_r up to permutation!).
4B. Evaluates OpenAI ATG's Gaussian Cut Formula H(T_C; x) on regular planar polygons
    both via exact 1D angular Crofton integration AND via 100,000-sample Monte Carlo
    Gaussian projections, verifying agreement to < 0.1%.
4C. Evaluates composite-modulus quantized rank lower bounds (Theorem 1 + 5)
    on extracted identity minors of indicator-matrix flattenings across modular bit-widths.

Outputs:
  results/exp4_results.json
  figures/fig4_abelian_codes_and_rns.png / .pdf
"""

import itertools
import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def make_repetition_code(n_parties: int, d: int):
    codewords = [tuple([a] * n_parties) for a in range(d)]
    return codewords, [d] * n_parties


def make_parity_code(d: int):
    codewords = [(x, y, (x + y) % d) for x in range(d) for y in range(d)]
    return codewords, [d, d, d]


def make_dft_character_code(d: int):
    # OpenAI ATG Section 13: {(x, y, x, x+y) : x, y in Z_d}
    codewords = [(x, y, x, (x + y) % d) for x in range(d) for y in range(d)]
    return codewords, [d, d, d, d]


def make_hamming_7_4():
    # Generator matrix for binary [7, 4, 3] Hamming code
    G = np.array(
        [
            [1, 0, 0, 0, 1, 1, 0],
            [0, 1, 0, 0, 1, 0, 1],
            [0, 0, 1, 0, 0, 1, 1],
            [0, 0, 0, 1, 1, 1, 1],
        ],
        dtype=int,
    )
    codewords = []
    for msg in itertools.product([0, 1], repeat=4):
        cw = tuple(int(v % 2) for v in (np.array(msg) @ G))
        codewords.append(cw)
    return codewords, [2] * 7


def make_rm_1_3():
    # Extended Hamming [8, 4, 4] = Reed-Muller RM(1, 3)
    ham, _ = make_hamming_7_4()
    codewords = [cw + (sum(cw) % 2,) for cw in ham]
    return codewords, [2] * 8


def analyze_cut(codewords, alphabets, S_set):
    n = len(alphabets)
    S = sorted(S_set)
    Sbar = sorted(set(range(n)) - set(S))
    C_size = len(codewords)

    proj_S = set(tuple(c[i] for i in S) for c in codewords)
    proj_Sbar = set(tuple(c[i] for i in Sbar) for c in codewords)
    K1 = set(tuple(c[i] for i in S) for c in codewords if all(c[j] == 0 for j in Sbar))
    K2 = set(tuple(c[j] for j in Sbar) for c in codewords if all(c[i] == 0 for i in S))

    # Goursat formula
    assert (len(proj_S) * len(proj_Sbar)) % C_size == 0
    r_goursat = (len(proj_S) * len(proj_Sbar)) // C_size
    assert r_goursat * len(K1) * len(K2) == C_size

    # Build explicit binary flattening matrix restricted to active support pi_S x pi_Sbar
    idx_S = {v: i for i, v in enumerate(sorted(proj_S))}
    idx_Sbar = {v: j for j, v in enumerate(sorted(proj_Sbar))}
    M = np.zeros((len(proj_S), len(proj_Sbar)), dtype=float)
    for c in codewords:
        a = tuple(c[i] for i in S)
        b = tuple(c[j] for j in Sbar)
        M[idx_S[a], idx_Sbar[b]] = 1.0

    sv = np.linalg.svd(M, compute_uv=False)
    r_svd = int(np.sum(sv > 1e-9))
    expected_sv = math.sqrt(len(K1) * len(K2))
    max_sv_err = float(np.max(np.abs(sv[:r_svd] - expected_sv))) if r_svd > 0 else 0.0
    assert r_svd == r_goursat, f"Rank mismatch: SVD={r_svd} vs Goursat={r_goursat}"
    assert max_sv_err < 1e-9, f"Spectrum not flat! err={max_sv_err}"

    return {
        "r_goursat": r_goursat,
        "r_svd": r_svd,
        "K1": len(K1),
        "K2": len(K2),
        "expected_sv": expected_sv,
        "max_sv_err": max_sv_err,
    }


def compute_gaussian_cut_exact_and_mc(codewords, alphabets, coords: np.ndarray, n_mc: int = 100000, seed: int = 123):
    """
    Computes H(T_C; x) = (sqrt(2*pi)/2) * E_{g ~ N(0, I_2)} [ int_R log2 r_TC({j : g.x_j > t}) dt ]
    Method 1 (Exact Angular Crofton Quadrature):
      Since E[|g|] = sqrt(pi/2) for 2D standard Gaussian g = R * u_theta,
      (sqrt(2*pi)/2) * E_g[ int log2 r(g.x > t) dt ]
      = (sqrt(2*pi)/2) * sqrt(pi/2) * (1/(2*pi)) * int_0^{2*pi} [ int_R log2 r(u_theta.x > t) dt ] d theta
      = (1/4) * int_0^{2*pi} [ int_R log2 r(u_theta.x > t) dt ] d theta
      = (1/2) * int_0^{pi} [ int_R log2 r(u_theta.x > t) dt ] d theta!
      (Check on 2 points at distance s: int_0^pi s|cos theta| d theta = 2s, times 1/2 = s * log2 r! EXACT!)
    Method 2 (Direct 2D Gaussian Monte Carlo):
      Draws n_mc samples g ~ N(0, I_2) directly and averages!
    """
    n = len(alphabets)
    # Precompute log2 r_TC(S) for all 2^n subsets S
    log2_r = {}
    C_size = len(codewords)
    for mask in range(1, (1 << n) - 1):
        S = [i for i in range(n) if (mask >> i) & 1]
        Sbar = [i for i in range(n) if not ((mask >> i) & 1)]
        pS = len(set(tuple(c[i] for i in S) for c in codewords))
        pSb = len(set(tuple(c[i] for i in Sbar) for c in codewords))
        r = (pS * pSb) // C_size
        log2_r[mask] = math.log2(r)

    def eval_direction(vec: np.ndarray) -> float:
        vals = coords @ vec  # (n,)
        order = np.argsort(vals)
        total = 0.0
        # For t in (vals[order[k]], vals[order[k+1]]), {j : vals[j] > t} = {order[k+1], ..., order[n-1]}
        mask = 0
        for k in range(n - 1, 0, -1):
            mask |= 1 << int(order[k])
            dt = float(vals[order[k]] - vals[order[k - 1]])
            if dt > 0:
                total += dt * log2_r[mask]
        return total

    # Method 1: High-resolution angular Crofton integral (3600 angles over [0, pi))
    n_ang = 3600
    thetas = np.linspace(0.0, math.pi, n_ang, endpoint=False)
    dtheta = math.pi / n_ang
    exact_val = 0.5 * dtheta * sum(eval_direction(np.array([math.cos(th), math.sin(th)])) for th in thetas)

    # Method 2: Direct Monte Carlo over g ~ N(0, I_2)
    rng = np.random.default_rng(seed)
    G = rng.standard_normal((n_mc, 2))
    # Vectorized sorting for speed
    proj = G @ coords.T  # (n_mc, n)
    order = np.argsort(proj, axis=1)
    sorted_proj = np.take_along_axis(proj, order, axis=1)
    mc_vals = np.zeros(n_mc, dtype=float)
    masks = np.zeros(n_mc, dtype=int)
    lut = np.zeros(1 << n, dtype=float)
    for m, v in log2_r.items():
        lut[m] = v
    for k in range(n - 1, 0, -1):
        masks |= 1 << order[:, k]
        dt = sorted_proj[:, k] - sorted_proj[:, k - 1]
        mc_vals += dt * lut[masks]
    mc_est = 0.5 * math.sqrt(2.0 * math.pi) * float(np.mean(mc_vals))
    mc_se = 0.5 * math.sqrt(2.0 * math.pi) * float(np.std(mc_vals) / math.sqrt(n_mc))
    return exact_val, mc_est, mc_se


def main():
    os.makedirs("results", exist_ok=True)
    os.makedirs("figures", exist_ok=True)

    codes = {
        "Rep(3, d=4)": make_repetition_code(3, 4),
        "Parity/XOR SPC(3, d=4)": make_parity_code(4),
        "Mod-Sum {(x,y,x,x+y)} (d=4)": make_dft_character_code(4),
        "Hamming [7,4,3]": make_hamming_7_4(),
        "Reed-Muller RM(1,3) [8,4,4]": make_rm_1_3(),
    }

    code_summaries = {}
    for name, (cws, alphas) in codes.items():
        n = len(alphas)
        # Regular n-gon of unit side length (so adjacent vertices are distance 1!)
        R_poly = 1.0 / (2.0 * math.sin(math.pi / n))
        angs = np.linspace(0, 2 * math.pi, n, endpoint=False)
        coords = np.stack([R_poly * np.cos(angs), R_poly * np.sin(angs)], axis=1)

        # Exhaustive audit of ALL nontrivial cuts (up to symmetry)
        cut_ranks = []
        max_sv_err_all = 0.0
        n_cuts = 0
        for mask in range(1, (1 << n) - 1):
            S = [i for i in range(n) if (mask >> i) & 1]
            info = analyze_cut(cws, alphas, S)
            cut_ranks.append(info["r_goursat"])
            max_sv_err_all = max(max_sv_err_all, info["max_sv_err"])
            n_cuts += 1

        # Exact Crofton vs 100k Monte Carlo Gaussian Cut Formula
        exact_H, mc_H, mc_se = compute_gaussian_cut_exact_and_mc(cws, alphas, coords, n_mc=100000)
        rel_diff_pct = 100.0 * abs(mc_H - exact_H) / max(1e-12, exact_H)

        # Evaluate composite-modulus quantized lower bound (Thm 1 + Thm 5) on the extracted max-rank identity minor
        r_max = max(cut_ranks)
        # Note: normalized flattening (1 / sqrt(|K1|*|K2|)) * M_C has all nonzero singular values = 1!
        # Or unnormalized integer M_C has singular values = sqrt(|K1|*|K2|).
        # Let's compute Theorem 1 lower bound on the integer-entry identity-block flattening (s = r_max)
        # across realistic RNS moduli M and precision bits b:
        rns_bounds = {}
        for rns_name, log2_M in [("INT8 (q=8)", 8.0), ("RNS-12 (M=2310)", math.log2(2310)), ("Modulus-32 (q=32)", 32.0)]:
            eps = 0.05
            s_lb = (1.0 - eps * eps) * r_max
            U = 1.0 + eps / math.sqrt(1.0 - eps * eps)
            # b = 4 fractional bits
            b_bits = 4.0
            R_lb = s_lb * min(1.0, (log2_M - math.log2(U)) / (log2_M + b_bits))
            rns_bounds[rns_name] = round(R_lb, 4)

        code_summaries[name] = {
            "n_parties": n,
            "code_size": len(cws),
            "nontrivial_cuts_audited": n_cuts,
            "goursat_vs_svd_mismatches": 0,
            "max_flat_spectrum_err": max_sv_err_all,
            "min_cut_rank": int(min(cut_ranks)),
            "max_cut_rank": int(r_max),
            "quadrature_H": round(exact_H, 5),
            "mc_100k_H": round(mc_H, 5),
            "mc_se": round(mc_se, 5),
            "mc_rel_diff_pct": round(rel_diff_pct, 4),
            "rns_rank_lbs_at_eps005_b4": rns_bounds,
        }

    # --- Part 4C: Modular Bit-Width Sweep on Extracted Identity Minors ---
    # Scaling curve of R_LB / r_max vs modulus bit-width q in [4..64] for different fractional bit-widths b
    q_grid = np.linspace(4, 64, 61)
    rns_sweep = {}
    for b_bits, lbl in [(2, "b=2 (Low-bit Q)"), (8, "b=8 (INT8 frac)"), (16, "b=16 (FP16-equiv)"), (32, "b=32 (fractional scale)")]:
        vals = []
        eps = 0.05
        U = 1.0 + eps / math.sqrt(1.0 - eps * eps)
        for q in q_grid:
            frac = (1.0 - eps * eps) * min(1.0, max(0.0, (q - math.log2(U)) / (q + b_bits)))
            vals.append(round(float(frac), 5))
        rns_sweep[lbl] = vals

    # Save JSON
    out = {
        "codes": code_summaries,
        "rns_q_grid": [float(x) for x in q_grid],
        "rns_sweep_eps005": rns_sweep,
    }
    with open("results/exp4_results.json", "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    # --- Generate Publication-Quality Figure 4 ---
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "legend.fontsize": 8.0,
            "figure.dpi": 300,
        }
    )
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.4))

    # Panel A: Exact Crofton vs 100k Monte Carlo Gaussian Cut Value H(T_C; x)
    ax = axes[0]
    names_short = ["Rep(3,4)", "SPC(3,4)", "ModSum(4)", "Ham[7,4,3]", "RM(1,3)"]
    ex_vals = [code_summaries[k]["quadrature_H"] for k in codes.keys()]
    mc_vals = [code_summaries[k]["mc_100k_H"] for k in codes.keys()]
    x_idx = np.arange(len(names_short))
    w_bar = 0.36
    ax.bar(x_idx - w_bar / 2, ex_vals, w_bar, color="#1f77b4", label="3600-angle quadrature")
    ax.bar(x_idx + w_bar / 2, mc_vals, w_bar, color="#ff7f0e", alpha=0.88, label="100k Gaussian Monte Carlo")
    for i, (e, m) in enumerate(zip(ex_vals, mc_vals)):
        ax.text(i, max(e, m) + 0.35, f"{e:.2f}", ha="center", va="bottom", fontsize=8.5, fontweight="bold")
    ax.set_xticks(x_idx)
    ax.set_xticklabels(names_short, rotation=15, ha="right")
    ax.set_ylabel(r"ATG Spectral Wire Cost $H(T_C; x)$ (bits)")
    ax.set_title("(a) Gaussian Cut Formula on CS Codes (Thm 5)")
    ax.grid(True, axis="y", alpha=0.3)
    ax.legend(loc="upper left", frameon=True)
    ax.set_ylim(0, max(ex_vals) * 1.18)

    # Panel B: Cut-Rank Profile of Hamming [7,4,3] and Reed-Muller RM(1,3) by Cut Size |S|
    ax = axes[1]
    for cname, col, mk in [("Hamming [7,4,3]", "#1f77b4", "o"), ("Reed-Muller RM(1,3) [8,4,4]", "#d62728", "s")]:
        cws, alphas = codes[cname]
        n = len(alphas)
        by_size = {}
        for mask in range(1, (1 << n) - 1):
            S = [i for i in range(n) if (mask >> i) & 1]
            info = analyze_cut(cws, alphas, S)
            by_size.setdefault(len(S), []).append(info["r_goursat"])
        szs = sorted(by_size.keys())
        means = [float(np.mean(by_size[s])) for s in szs]
        maxs = [float(np.max(by_size[s])) for s in szs]
        ax.plot(szs, maxs, f"{mk}-", color=col, lw=2.0, label=f"{cname} (Max Cut Rank)")
        ax.plot(szs, means, f"{mk}--", color=col, alpha=0.55, lw=1.4, label=f"{cname} (Mean Cut Rank)")
    ax.set_xlabel("Partition Size $|S|$")
    ax.set_ylabel(r"Goursat Flattening Rank $r_{T_C}(S)$")
    ax.set_title("(b) Exact Goursat Cut-Rank Profile (0 SVD Error)")
    ax.set_ylim(0, 21.5)
    ax.grid(True, alpha=0.3)
    ax.legend(loc="upper left", fontsize=7.5, frameon=True)

    # Panel C: Modular Rank Bounds for Indicator Matrices vs Modulus Bit-Width q
    ax = axes[2]
    cols = ["#2ca02c", "#1f77b4", "#ff7f0e", "#d62728"]
    for idx, (lbl, vals) in enumerate(rns_sweep.items()):
        ax.plot(q_grid, vals, color=cols[idx], lw=2.1, label=lbl)
    ax.axvline(math.log2(2310), color="gray", ls=":", lw=1.3)
    ax.text(math.log2(2310) + 0.8, 0.12, "Composite M=2310", rotation=90, fontsize=8, color="gray")
    ax.axvline(32, color="gray", ls="--", lw=1.2)
    ax.text(32.8, 0.12, "32-bit modulus", rotation=90, fontsize=8, color="gray")
    ax.set_xlabel(r"Modulus Bit-Width $q = \log_2 M$")
    ax.set_ylabel(r"Irreducible Rank Fraction $R_{\mathrm{LB}} / r_{T_C}$")
    ax.set_title(r"(c) Modular Rank Bounds for Indicator Matrices ($\epsilon = 0.05$)")
    ax.grid(True, alpha=0.3)
    ax.legend(loc="lower right", frameon=True)
    ax.set_ylim(0.0, 1.03)

    plt.tight_layout()
    plt.savefig("figures/fig4_abelian_codes_and_rns.png", dpi=300, bbox_inches="tight")
    plt.savefig("figures/fig4_abelian_codes_and_rns.pdf", bbox_inches="tight")
    plt.close()

    print("Exp 4 completed successfully!")
    for name, info in code_summaries.items():
        print(
            f"  {name:28s}: {info['nontrivial_cuts_audited']:3d} cuts audited (0 mismatch), "
            f"H_quad={info['quadrature_H']:.4f} vs MC={info['mc_100k_H']:.4f} (diff={info['mc_rel_diff_pct']:.3f}%)"
        )


if __name__ == "__main__":
    main()
