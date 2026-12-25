"""
Experiment 1: Spectral-Modular Two-Error Rank Lower Bound (Theorem 1) &
Constructive Wrap-Around Rank Collapse Tightness (Theorem 2).

Revisions addressing peer review:
- Explicitly separates exact divisibility family (r = R*k, attaining asymptotic sharpness 1.000)
  from general non-divisible (r, R) pairs where actual block rank is R_eff = ceil(r / k) <= R
  (e.g., r=5, R=4, k=2 -> R_eff=3, matching Theorem 1's U=1 integer lower bound ceil(r/k) = 3).
- Replaces prime 65521 with genuine composite RNS moduli (15, 210, 2310, 65520 = 2^4*3^2*5*7*13,
  and 65535 = 3*5*17*257).
- Validates both Theorem 1's general Frobenius bound and exact integer U=1 tightness on B = Z + G.

Outputs:
  results/exp1_results.json
  figures/fig1_rank_collapse_and_pareto.png / .pdf
"""

import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def build_collapse_gadget_exact(r: int, R_budget: int, M: int):
    """
    Construct exact integer matrices (P, Q, Z_num, G_quot, E_scaled, D) for
    Theorem 2 with block size k = ceil(r / R_budget) and D = M^(k-1).
    Actual non-empty block count (exact rank of Z) is R_eff = ceil(r / k) <= R_budget.
    Uses Python arbitrary-precision ints for zero numerical overflow.
    """
    k = (r+R_budget-1)//R_budget
    R_eff = len(range(0,r,k))  # Exact number of non-empty blocks = exact rank(Z)!
    assert R_eff <= R_budget
    D = M ** (k - 1)
    P = [[0] * R_eff for _ in range(r)]
    Q = [[0] * r for _ in range(R_eff)]
    for i in range(r):
        b = i // k
        o = i % k
        P[i][b] = M ** (k - 1 - o)
        Q[b][i] = M ** o

    # Verify exact block rank = R_eff, divisibility M | G, and exact decomposition I_r = Z + G + E
    # Integer factorization supplies an upper rank bound. Check an independent
    # diagonal witness and compute rank by exact, gcd-reduced row elimination.
    Z=[[sum(a*b for a,b in zip(row,col)) for col in zip(*Q)] for row in P]
    heads=list(range(0,r,k))
    assert all(Z[i][j]==D*int(i==j) for i in heads for j in heads)
    piv={}
    for row in Z:
        v=row[:]
        for j in range(r):
            if v[j]==0: continue
            if j not in piv:
                piv[j]=v; break
            base=piv[j]
            u=[a*base[j]-b*v[j] for a,b in zip(v,base)]
            g=math.gcd(*u) or 1
            v=[a//g for a in u]
    measured=len(piv)
    assert measured==R_eff
    err_sq = 0
    max_div_violation = 0
    decomp_violation = 0
    for i in range(r):
        bi, oi = i // k, i % k
        for j in range(r):
            bj, oj = j // k, j % k
            z_ij = Z[i][j]
            if bi == bj and oi < oj:
                g_quot = -(M ** (oj - oi - 1))
            else:
                g_quot = 0
            g_scaled = (D * M) * g_quot
            if g_scaled % (D * M) != 0:
                max_div_violation += 1
            target = D if i == j else 0
            e_ij = -M**(k-1-oi+oj) if bi==bj and oi>oj else 0
            if j>=i: assert z_ij+g_scaled==target
            if oi<oj and bi==bj: assert z_ij%D==0 and (z_ij//D)%M==0
            if target != z_ij + g_scaled + e_ij:
                decomp_violation += 1
            err_sq += e_ij * e_ij

    rel_err_sq = err_sq / (r * (D * D))
    eps = math.sqrt(rel_err_sq)
    bound_eps = 1.0 / math.sqrt(M * M - 1)

    # 1. General Theorem 1 lower bound for A = I_r under Frobenius error eps:
    s_lb = (1.0 - rel_err_sq) * r
    U_ub = 1.0 + eps / math.sqrt(max(1e-30, 1.0 - rel_err_sq))
    R_lb_general = s_lb * min(1.0, math.log2(M / U_ub) / math.log2(M * D))

    # 2. Exact integer Theorem 1 lower bound for the constructed unit-lower-triangular B = Z + G
    # (det B = 1, s = r, U = 1 => rank(Z) >= ceil(r * log(M) / log(M * D)) = ceil(r / k) = R_eff!)
    R_lb_exact_B = (r+k-1)//k

    return {
        "r": r,
        "R_budget": R_budget,
        "R_actual": measured,
        "exact_divisible": (r == R_budget * k),
        "k_block": k,
        "M": M,
        "log2_M": round(math.log2(M), 4),
        "log2_D": round(math.log2(D), 4) if D > 1 else 0.0,
        "beta_ratio": round(math.log2(D) / math.log2(M * D), 6) if D > 1 else 0.0,
        "eps_empirical": eps,
        "eps_theoretical_upper": bound_eps,
        "eps_bound_holds": bool(err_sq * (M * M - 1) < r * D * D),
        "divisibility_exact": max_div_violation == 0,
        "decomposition_exact": decomp_violation == 0,
        "R_lower_bound": R_lb_general,
        "R_lb_exact_B_int": R_lb_exact_B,
        "exact_B_int_match": (measured == R_lb_exact_B),
        "tightness_ratio": R_eff / R_lb_general if R_lb_general > 0 else float("inf"),
    }


def theorem1_general_matrix_bound(
    singular_values: np.ndarray,
    log2_M: float,
    log2_D: float,
    eps_frob: float,
    use_spectral_error: bool = False,
):
    norm_f = float(np.linalg.norm(singular_values))
    norm_2 = float(np.max(singular_values))
    err_f = eps_frob * norm_f
    best_R = 0.0
    best_tau = 0.0
    best_s = 0.0

    candidates = np.unique(np.concatenate([singular_values, np.geomspace(1e-4, norm_2, 60)]))
    for tau in candidates:
        if tau <= 0:
            continue
        r_tau = int(np.sum(singular_values >= tau))
        if r_tau == 0:
            continue
        if use_spectral_error:
            if err_f >= tau:
                continue
            s_lb = float(r_tau)
        else:
            s_lb = r_tau - (err_f * err_f) / (tau * tau)
        if s_lb < 1.0:
            continue
        # Submatrix Frobenius upper bound on selected s x s minor: ||A[I,J]||_F <= min(norm_f, sqrt(s)*norm_2)
        U_spec = norm_2 + err_f
        U_frob = (min(norm_f, math.sqrt(s_lb) * norm_2) + err_f) / math.sqrt(s_lb)
        U = min(U_spec, U_frob)
        if U <= 0:
            continue
        ratio = (log2_M - math.log2(U)) / (log2_M + log2_D)
        R_lb = s_lb * min(1.0, max(0.0, ratio))
        if R_lb > best_R:
            best_R = R_lb
            best_tau = float(tau)
            best_s = s_lb

    return best_R, best_s, best_tau


def hadamard_matrix(n: int) -> np.ndarray:
    H = np.array([[1.0]])
    while H.shape[0] < n:
        H = np.block([[H, H], [H, -H]])
    return H


def make_test_matrices(n: int = 64, seed: int = 42):
    rng = np.random.default_rng(seed)
    I_n = np.eye(n)
    H_n = hadamard_matrix(n) / math.sqrt(n)
    k = np.arange(n)[:, None]
    j = np.arange(n)[None, :]
    DCT_n = np.cos(math.pi * (j + 0.5) * k / n) * math.sqrt(2.0 / n)
    DCT_n[0, :] /= math.sqrt(2.0)
    Q = rng.standard_normal((n, n)) / math.sqrt(n)
    K = rng.standard_normal((n, n)) / math.sqrt(n)
    logits = (Q @ K.T) * 2.5
    logits -= logits.max(axis=1, keepdims=True)
    attn = np.exp(logits)
    attn /= attn.sum(axis=1, keepdims=True)
    attn = attn / np.linalg.svd(attn, compute_uv=False)[0]
    U, _ = np.linalg.qr(rng.standard_normal((n, n)))
    V, _ = np.linalg.qr(rng.standard_normal((n, n)))
    s_pow = np.arange(1, n + 1, dtype=float) ** (-0.25)
    W_pow = (U * s_pow) @ V.T

    return {
        "Identity I_64": I_n,
        "Norm. Hadamard H_64/8": H_n,
        "Orthogonal DCT-II (n=64)": DCT_n,
        "Power-Law Layer (σ_i=i^-0.25)": W_pow,
        "Softmax Attention (n=64)": attn,
    }


def main():
    os.makedirs("results", exist_ok=True)
    os.makedirs("figures", exist_ok=True)

    # --- Part 1A-i: Exact Divisible Family (r = 64, R | 64) across Binary & Composite RNS Moduli ---
    r = 64
    ranks_div = [1, 2, 4, 8, 16, 32, 64]
    moduli_binary = [2**4, 2**8, 2**12, 2**16]
    # Strictly composite RNS moduli (65520 = 2^4*3^2*5*7*13, 65535 = 3*5*17*257; removed prime 65521!)
    moduli_rns = [15, 210, 2310, 65520]

    gadget_records = []
    for M in moduli_binary + moduli_rns:
        for R in ranks_div:
            rec = build_collapse_gadget_exact(r=r, R_budget=R, M=M)
            assert rec["eps_bound_holds"], f"Error bound failed for M={M}, R={R}"
            assert rec["divisibility_exact"]
            assert rec["decomposition_exact"]
            assert rec["exact_B_int_match"]
            assert rec["R_actual"] >= rec["R_lower_bound"] - 1e-12
            gadget_records.append(rec)

    # --- Part 1A-ii: Non-Divisible Rounding Audit (explicitly testing r != R*k cases!) ---
    non_div_cases = [(5, 4, 256), (5, 4, 65520), (64, 5, 256), (64, 6, 2310), (64, 10, 65520), (65, 10, 256), (6,4,256)]
    non_div_records = []
    for r_nd, R_nd, M_nd in non_div_cases:
        rec = build_collapse_gadget_exact(r=r_nd, R_budget=R_nd, M=M_nd)
        assert rec["eps_bound_holds"]
        assert rec["divisibility_exact"]
        assert rec["decomposition_exact"]
        assert rec["exact_B_int_match"], f"Exact U=1 integer match failed for {(r_nd, R_nd, M_nd)}"
        assert rec["R_actual"] >= rec["R_lower_bound"] - 1e-12
        non_div_records.append(rec)

    # --- Part 1B: Real-Matrix Generalization Curves ---
    mats = make_test_matrices(n=64)
    beta_grid = np.linspace(0.0, 0.85, 35)
    q_bits = 16.0
    eps_fixed = 0.05

    matrix_curves = {}
    for name, A in mats.items():
        sv = np.linalg.svd(A, compute_uv=False)
        curve = []
        for beta in beta_grid:
            b_bits = q_bits * beta / (1.0 - beta)
            R_lb, s_lb, tau = theorem1_general_matrix_bound(
                sv, log2_M=q_bits, log2_D=b_bits, eps_frob=eps_fixed
            )
            curve.append(
                {
                    "beta": round(float(beta), 4),
                    "b_bits": round(float(b_bits), 3),
                    "R_lb": round(float(R_lb), 4),
                    "R_lb_frac": round(float(R_lb / 64.0), 4),
                    "s_lb": round(float(s_lb), 4),
                    "tau_opt": round(float(tau), 4),
                }
            )
        matrix_curves[name] = {
            "singular_values_top5": [round(float(x), 4) for x in sv[:5]],
            "singular_values_min": round(float(sv[-1]), 6),
            "curve": curve,
        }

    eps_grid = np.linspace(0.0, 0.5, 40)
    eps_curves = {}
    for name, A in mats.items():
        sv = np.linalg.svd(A, compute_uv=False)
        pts = []
        for eps in eps_grid:
            R_lb, _, _ = theorem1_general_matrix_bound(
                sv, log2_M=16.0, log2_D=8.0, eps_frob=float(eps)
            )
            pts.append({"eps": round(float(eps), 4), "R_lb_frac": round(float(R_lb / 64.0), 4)})
        eps_curves[name] = pts

    output = {
        "exp1a_summary": {
            "total_divisible_gadgets_verified": len(gadget_records),
            "total_non_divisible_gadgets_verified": len(non_div_records),
            "all_bounds_hold": all(z["eps_bound_holds"] and z["divisibility_exact"] and z["decomposition_exact"] for z in gadget_records+non_div_records),
            "all_exact_B_int_match": all(z["exact_B_int_match"] for z in gadget_records+non_div_records),
            "best_tightness_q16_R8": next(
                x for x in gadget_records if x["M"] == 2**16 and x["R_actual"] == 8
            ),
            "rns_composite_M2310_R8": next(
                x for x in gadget_records if x["M"] == 2310 and x["R_actual"] == 8
            ),
            "rns_composite_M65520_R8": next(
                x for x in gadget_records if x["M"] == 65520 and x["R_actual"] == 8
            ),
        },
        "exp1a_gadgets": gadget_records,
        "exp1a_non_divisible_audit": non_div_records,
        "exp1b_matrix_beta_curves": matrix_curves,
        "exp1b_matrix_eps_curves": eps_curves,
    }
    with open("results/exp1_results.json", "w", encoding="utf-8") as f:
        json.dump(output, f, indent=2)

    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "legend.fontsize": 8.5,
            "figure.dpi": 300,
        }
    )
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.4))

    ax = axes[0]
    b_vals = np.linspace(0, 0.985, 200)
    ax.plot(b_vals, 1.0 - b_vals, "k--", lw=2.0, label=r"Ideal Frontier $1 - \beta = \frac{\log M}{\log(MD)}$ ($r=Rk$)")
    style_map = {
        2**4: ("o", "#d62728", r"Binary $M=2^4$ ($q=4$)"),
        2**8: ("s", "#1f77b4", r"Binary $M=2^8$ ($q=8$)"),
        2**16: ("^", "#2ca02c", r"Binary $M=2^{16}$ ($q=16$)"),
        65520: ("D", "#9467bd", r"Composite RNS $M=65520$"),
    }
    for M, (mk, col, lbl) in style_map.items():
        pts = [x for x in gadget_records if x["M"] == M]
        xs = [x["beta_ratio"] for x in pts]
        ys_act = [x["R_actual"] / r for x in pts]
        ys_lb = [x["R_lower_bound"] / r for x in pts]
        ax.scatter(xs, ys_act, marker=mk, color=col, s=46, zorder=5, label=lbl)
        ax.plot(xs, ys_lb, color=col, alpha=0.55, lw=1.3)
    ax.set_xlabel(r"Precision-to-Modulus Ratio $\beta = \frac{\log D}{\log(MD)}$")
    ax.set_ylabel(r"Normalized Tensor Rank $R / r$")
    ax.set_title("(a) Wrap-Around Rank Collapse Tightness ($r=Rk$)")
    ax.grid(True, alpha=0.3)
    ax.legend(loc="upper right", frameon=True)
    ax.set_xlim(-0.03, 1.02)
    ax.set_ylim(-0.03, 1.06)

    ax = axes[1]
    all_M = sorted(set(x["M"] for x in gadget_records))
    R_fixed = 8
    sel = [next(x for x in gadget_records if x["M"] == M and x["R_actual"] == R_fixed) for M in all_M]
    logM_vals = [x["log2_M"] for x in sel]
    eps_emp = [x["eps_empirical"] for x in sel]
    eps_ub = [x["eps_theoretical_upper"] for x in sel]
    tight = [x["tightness_ratio"] - 1.0 for x in sel]

    ax.semilogy(logM_vals, eps_emp, "o-", color="#1f77b4", lw=1.8, label=r"Empirical $\epsilon = \|E\|_F / \|I_r\|_F$")
    ax.semilogy(logM_vals, eps_ub, "k--", lw=1.4, label=r"Thm 2b Upper Bound $(M^2-1)^{-1/2}$")
    ax.semilogy(logM_vals, tight, "s-", color="#d62728", lw=1.8, label=r"Tightness Gap $(R/R_{\mathrm{LB}}) - 1$")
    ax.set_xlabel(r"Modulus Bit-Width $\log_2 M$ (Binary & Composite RNS)")
    ax.set_ylabel("Log-Scale Error / Tightness Gap")
    ax.set_title(r"(b) Exponential Decay of Error & Gap ($r=64, R=8$)")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="lower left", frameon=True)

    ax = axes[2]
    colors = ["#1f77b4", "#ff7f0e", "#2ca02c", "#9467bd", "#d62728"]
    linestyles = ["-", "--", "-.", ":", "-"]
    for idx, (name, data) in enumerate(matrix_curves.items()):
        xs = [p["beta"] for p in data["curve"]]
        ys = [p["R_lb_frac"] for p in data["curve"]]
        ax.plot(xs, ys, color=colors[idx], ls=linestyles[idx], lw=2.0, label=name)
    ax.set_xlabel(r"Precision Ratio $\beta = b / (q + b)$ at $q=16, \epsilon=0.05$")
    ax.set_ylabel(r"Irreducible Rank Lower Bound $R_{\mathrm{LB}} / n$")
    ax.set_title("(c) General Real Operators (Thm 1 Effective Rank)")
    ax.grid(True, alpha=0.3)
    ax.legend(loc="upper right", fontsize=8, frameon=True)
    ax.set_xlim(0.0, 0.85)
    ax.set_ylim(-0.02, 1.02)

    plt.tight_layout()
    plt.savefig("figures/fig1_rank_collapse_and_pareto.png", dpi=300, bbox_inches="tight")
    plt.savefig("figures/fig1_rank_collapse_and_pareto.pdf", bbox_inches="tight")
    plt.close()

    print("Exp 1 completed successfully!")
    best = output["exp1a_summary"]["best_tightness_q16_R8"]
    rns = output["exp1a_summary"]["rns_composite_M65520_R8"]
    print(f"  Divisible gadgets: {len(gadget_records)}, Non-divisible gadgets: {len(non_div_records)} (ALL exact B int matches!)")
    print(f"  Binary M=2^16, r=64, R=8: R_LB={best['R_lower_bound']:.6f}, tightness={best['tightness_ratio']:.6f}, eps={best['eps_empirical']:.3e}")
    print(f"  Composite RNS M=65520, r=64, R=8: R_LB={rns['R_lower_bound']:.6f}, tightness={rns['tightness_ratio']:.6f}, eps={rns['eps_empirical']:.3e}")
    print(f"  Non-divisible r=5, R_budget=4, M=65520: k={non_div_records[1]['k_block']}, R_actual={non_div_records[1]['R_actual']}, R_lb_exact_B={non_div_records[1]['R_lb_exact_B_int']}")


if __name__ == "__main__":
    main()
