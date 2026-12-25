"""
Experiment 2: Multipartite Cut-Rank Blindness & Conditional ATG Quantized-Modular Wire Lower Bound
(Theorem 3: Y_d vs Little Coppersmith-Winograd U_d).

Revisions addressing peer review:
- Explicitly states the exact per-copy lower bound formula:
    LB(n, d, m, t) / log2(d) = 3/2 - 3t/(1-t) - [3*log2(3)/(2(1-t)) + 3*log2(m)/2] / (n * log2(d))
  where t = alpha + beta < 1/7 gives asymptotic limit > 1 (specifically 7/6 at t=0.1, NOT 3/2;
  reaching 3/2 requires t -> 0 and log(m) = o(n)).
- Explicitly distinguishes:
    (i)  Conditional lower bound on Y_d^{⊗n} for fixed summand budget m (e.g., m=3), vs.
    (ii) Equal-summand-budget separation at m = 3^n (the exact term count of U_d^{⊗n}), where
         the asymptotic limit is 3/2 - 3t/(1-t) - 3*log2(3)/(2*log2(d)): fails at d=16 (0.906 < 1),
         and strictly exceeds 1.0 whenever d > 27 (e.g., d=64, 128, 256) with small t!
- Labels alternating SVD results accurately as observed achievable 3-wire error (not global proof),
  alongside the exact subspace-projection lower wall sqrt(max(d-3, 0)/d).

Outputs:
  results/exp2_results.json
  figures/fig2_multipartite_separation.png / .pdf
"""

import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def build_ghz(d: int) -> np.ndarray:
    T = np.zeros((d, d, d), dtype=float)
    for i in range(d):
        T[i, i, i] = 1.0
    return T


def build_little_cw(d: int) -> np.ndarray:
    T = np.zeros((d, d, d), dtype=float)
    for j in range(1, d):
        T[0, j, j] += 1.0
        T[j, 0, j] += 1.0
        T[j, j, 0] += 1.0
    return T


def mode_flattenings(T: np.ndarray):
    d = T.shape[0]
    f1 = T.reshape(d, d * d)
    f2 = np.transpose(T, (1, 0, 2)).reshape(d, d * d)
    f3 = np.transpose(T, (2, 0, 1)).reshape(d, d * d)
    return [f1, f2, f3]


def fit_three_pairwise_wires_als(T: np.ndarray, bond_dim: int, n_iters: int = 80, seed: int = 0):
    """
    Fit a 3-way tensor T in R^{d x d x d} by a sum of THREE single-edge pairwise wires,
    each of rank <= bond_dim (matching the wire structure of U_d).
    Returns the best observed relative Frobenius approximation error across 6 multi-start ALS runs.
    """
    d = T.shape[0]
    norm_T = float(np.linalg.norm(T))
    best_rel_err = float("inf")

    for restart in range(6):
        rng = np.random.default_rng(seed + restart * 17)
        if restart == 0:
            W1 = np.zeros_like(T)
            W2 = np.zeros_like(T)
            W3 = np.zeros_like(T)
            U, s, Vt = np.linalg.svd(T[0, :, :], full_matrices=False)
            r = min(bond_dim, len(s))
            W1[0, :, :] = (U[:, :r] * s[:r]) @ Vt[:r, :]
        else:
            W1 = rng.standard_normal((d, d, d)) * 0.05
            W2 = rng.standard_normal((d, d, d)) * 0.05
            W3 = rng.standard_normal((d, d, d)) * 0.05

        def project_wire(R: np.ndarray, iso_mode: int, k: int) -> np.ndarray:
            perm = [iso_mode] + [m for m in range(3) if m != iso_mode]
            inv_perm = np.argsort(perm)
            Rp = np.transpose(R, perm)
            U0, _, _ = np.linalg.svd(Rp.reshape(d, d * d), full_matrices=False)
            u = U0[:, 0]
            for _ in range(4):
                M = np.tensordot(u, Rp, axes=([0], [0]))
                Um, sm, Vtm = np.linalg.svd(M, full_matrices=False)
                rk = min(k, len(sm))
                Mk = (Um[:, :rk] * sm[:rk]) @ Vtm[:rk, :]
                denom = float(np.sum(Mk * Mk))
                if denom < 1e-18:
                    return np.zeros_like(R)
                u = np.tensordot(Rp, Mk, axes=([1, 2], [0, 1])) / denom
                nu = float(np.linalg.norm(u))
                if nu < 1e-18:
                    return np.zeros_like(R)
                u = u / nu
            M = np.tensordot(u, Rp, axes=([0], [0]))
            Um, sm, Vtm = np.linalg.svd(M, full_matrices=False)
            rk = min(k, len(sm))
            Mk = (Um[:, :rk] * sm[:rk]) @ Vtm[:rk, :]
            out = np.einsum("i,jk->ijk", u, Mk)
            return np.transpose(out, inv_perm)

        for _ in range(n_iters):
            W1 = project_wire(T - W2 - W3, iso_mode=0, k=bond_dim)
            W2 = project_wire(T - W1 - W3, iso_mode=1, k=bond_dim)
            W3 = project_wire(T - W1 - W2, iso_mode=2, k=bond_dim)

        err = float(np.linalg.norm(T - (W1 + W2 + W3))) / norm_T
        if err < best_rel_err:
            best_rel_err = err
    return best_rel_err


def atg_per_copy_wire_lb(d: int, n: int, alpha: float, beta: float, log2_m: float) -> float:
    """
    Exact Theorem 3(b) normalized per-copy wire-capacity lower bound on the unit equilateral triangle:
        LB / (n * log2 d) = 3/2 - 3t/(1-t) - [3*log2(3)/(2(1-t)) + 3*log2(m)/2] / (n * log2 d)
    where t = alpha + beta < 1.
    Accepts log2_m directly so BOTH fixed m (log2_m = log2(3)) AND exponential m = 3^n
    (log2_m = n * log2(3)) are computed without overflow!
    """
    t = alpha + beta
    if t >= 0.999:
        return 0.0
    asymptotic_fixed_m = 1.5 - (3.0 * t) / (1.0 - t)
    finite_n_deduction = (1.5 * math.log2(3.0) / (1.0 - t) + 1.5 * log2_m) / (n * math.log2(d))
    return max(0.0, asymptotic_fixed_m - finite_n_deduction)


def main():
    os.makedirs("results", exist_ok=True)
    os.makedirs("figures", exist_ok=True)

    # --- Part 2A: Exact Cut-Rank Blindness Audit ---
    dims = [2, 4, 8, 16, 32]
    cut_audit = []
    for d in dims:
        Y = build_ghz(d)
        U = build_little_cw(d)
        ranks_Y = [int(np.linalg.matrix_rank(F)) for F in mode_flattenings(Y)]
        ranks_U = [int(np.linalg.matrix_rank(F)) for F in mode_flattenings(U)]
        assert ranks_Y == [d, d, d] and ranks_U == [d, d, d]
        cut_audit.append(
            {
                "d": d,
                "Y_cut_ranks": ranks_Y,
                "U_cut_ranks": ranks_U,
                "cut_ranks_identical": True,
                "Y_atg_cost_bits": round(1.5 * math.log2(d), 4),
                "U_max_wire_bits": round(math.log2(max(1, d - 1)), 4),
            }
        )

    # --- Part 2B: Observed 3-Pairwise-Wire ALS Fit (Y_d vs U_d) ---
    dim_wall_sweep = []
    for d in [4, 6, 8, 12, 16]:
        Yd = build_ghz(d)
        Ud = build_little_cw(d)
        err_Y = fit_three_pairwise_wires_als(Yd, bond_dim=d - 1, n_iters=50, seed=7)
        err_U = fit_three_pairwise_wires_als(Ud, bond_dim=d - 1, n_iters=50, seed=7)
        dim_wall_sweep.append(
            {
                "d": d,
                "bond_dim_c": d - 1,
                "observed_als_err_Y_ghz": round(err_Y, 6),
                "observed_als_err_U_cw": round(err_U, 6),
                "subspace_lower_wall_Y": round(math.sqrt(max(0, d - 3) / d), 6),
            }
        )

    # --- Part 2C-i: Conditional Fixed-m Lower Bound (m=3, d=16) ---
    n_grid = [5, 10, 20, 50, 100, 250, 500, 1000]
    d_phase = 16
    configs = [
        ("t = 0.02 (lim = 1.439)", 0.00, 0.02),
        ("t = 0.05 (lim = 1.342)", 0.01, 0.04),
        ("t = 0.10 (lim = 7/6 = 1.167)", 0.02, 0.08),
        ("t = 0.14 (lim = 1.012)", 0.04, 0.10),
    ]
    finite_n_fixed_m = {}
    for label, a, b in configs:
        finite_n_fixed_m[label] = [
            {"n": n, "lb_over_logd": round(atg_per_copy_wire_lb(d_phase, n, a, b, math.log2(3.0)), 5)}
            for n in n_grid
        ]

    # --- Part 2C-ii: Equal-Summand-Budget Audit (m = 3^n, matching U_d^{⊗n} exactly!) ---
    # Per-copy limit = 3/2 - 3t/(1-t) - 3*log2(3)/(2*log2(d)). Exceeds 1 iff d > 27 (for small t)!
    equal_budget_m3n = {}
    for d_eq in [16, 32, 64, 128, 256]:
        lim_t0 = 1.5 - 1.5 * math.log2(3.0) / math.log2(d_eq)
        lim_t002 = 1.5 - 3.0 * 0.02 / 0.98 - 1.5 * math.log2(3.0) / math.log2(d_eq)
        n100_t002 = atg_per_copy_wire_lb(d_eq, 100, 0.005, 0.015, 100 * math.log2(3.0))
        equal_budget_m3n[str(d_eq)] = {
            "d": d_eq,
            "limit_t0_m3n": round(lim_t0, 5),
            "limit_t002_m3n": round(lim_t002, 5),
            "n100_t002_m3n": round(n100_t002, 5),
            "strict_separation_gt1_at_t002": bool(lim_t002 > 1.0),
        }

    # 2D phase map over (t, log2_d) for equal-budget m = 3^n at n = 200
    t_2d = np.linspace(0.0, 0.12, 45)
    logd_2d = np.linspace(4.0, 10.0, 45)  # d from 16 to 1024
    Z_phase = np.zeros((len(t_2d), len(logd_2d)))
    for it, tv in enumerate(t_2d):
        for idd, ld in enumerate(logd_2d):
            d_val = 2.0 ** ld
            Z_phase[it, idd] = max(0.0, 1.5 - 3.0 * tv / (1.0 - tv) - (1.5 * math.log2(3.0) / (1.0 - tv) + 1.5 * 200 * math.log2(3.0)) / (200 * ld))

    results = {
        "exp2a_cut_rank_audit": cut_audit,
        "exp2b_dim_wall_sweep": dim_wall_sweep,
        "exp2c_finite_n_fixed_m3": finite_n_fixed_m,
        "exp2c_equal_budget_m3n": equal_budget_m3n,
    }
    with open("results/exp2_results.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "legend.fontsize": 8.2,
            "figure.dpi": 300,
        }
    )
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.4))

    ax = axes[0]
    ds = [x["d"] for x in dim_wall_sweep]
    ey = [x["observed_als_err_Y_ghz"] for x in dim_wall_sweep]
    eu = [x["observed_als_err_U_cw"] for x in dim_wall_sweep]
    ew = [x["subspace_lower_wall_Y"] for x in dim_wall_sweep]
    ax.plot(ds, ey, "o-", color="#d62728", lw=2.2, ms=7, label=r"GHZ $Y_d$ (ALS approximation)")
    ax.plot(ds, ew, "k--", lw=1.6, label=r"Exact optimum (Prop. 1): $\sqrt{\max(d-3,0)/d}$")
    ax.plot(ds, eu, "s-", color="#2ca02c", lw=2.2, ms=7, label=r"Little CW $U_d$ (Cut Ranks $= d$)")
    ax.set_xlabel("Local Dimension $d$ (Wire Bond Budget $c = d-1$)")
    ax.set_ylabel("Relative Frobenius Error")
    ax.set_title("(a) Cut-Rank Blindness: $Y_d$ vs $U_d$ Wire Fit")
    ax.grid(True, alpha=0.3)
    ax.legend(loc="center right", frameon=True)
    ax.set_ylim(-0.05, 1.05)

    ax = axes[1]
    cols = ["#1f77b4", "#2ca02c", "#ff7f0e", "#d62728"]
    for idx, (label, pts) in enumerate(finite_n_fixed_m.items()):
        xs = [p["n"] for p in pts]
        ys = [p["lb_over_logd"] for p in pts]
        ax.semilogx(xs, ys, "o-", color=cols[idx], lw=1.9, ms=5, label=label)
    ax.axhline(1.5, color="black", ls="--", lw=1.4, label=r"$t\to 0$ Limit $3/2$")
    ax.axhline(7.0 / 6.0, color="#ff7f0e", ls=":", lw=1.3, label=r"$t=0.10$ Limit $7/6$")
    ax.axhline(1.0, color="#7f7f7f", ls="-.", lw=1.6, label=r"Cut / $U_d$ Barrier $= 1.0$")
    ax.set_xlabel(r"Copies $n$ (Conditional Fixed $m=3$, $d=16$)")
    ax.set_ylabel(r"Per-Copy Wire LB / $\log_2 d$")
    ax.set_title("(b) Exact Fixed-$m$ Conditional Bound (Thm 3b)")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="lower right", fontsize=7.4, frameon=True)
    ax.set_ylim(0.3, 1.62)

    ax = axes[2]
    im = ax.contourf(logd_2d, t_2d, Z_phase, levels=np.linspace(0.5, 1.35, 18), cmap="viridis")
    cs = ax.contour(logd_2d, t_2d, Z_phase, levels=[1.0, 1.15], colors=["white", "#ffdd57"], linewidths=[2.4, 1.6])
    ax.clabel(cs, fmt={1.0: "Equal-Budget > 1.0", 1.15: "1.15"}, fontsize=8.0)
    ax.axvline(math.log2(27.0), color="#ff6b6b", ls="--", lw=1.5, label=r"Asymptotic ref. $d=27$ ($t=0, m=3^n$)")
    ax.legend(loc="upper right", fontsize=7.2, frameon=True, framealpha=0.92)
    cbar = fig.colorbar(im, ax=ax)
    cbar.set_label(r"Equal-Budget ($m=3^n$) LB / $\log_2 d$")
    ax.set_xlabel(r"Log Dimension $\log_2 d$ ($d \in [16, 1024]$)")
    ax.set_ylabel(r"Combined Slack $t = \alpha + \beta$")
    ax.set_title(r"(c) Equal-Budget ($m=3^n, n=200$) Separation")

    plt.tight_layout()
    plt.savefig("figures/fig2_multipartite_separation.png", dpi=300, bbox_inches="tight")
    plt.savefig("figures/fig2_multipartite_separation.pdf", bbox_inches="tight")
    plt.close()

    print("Exp 2 completed successfully!")
    for k, v in equal_budget_m3n.items():
        print(f"  Equal-budget m=3^n, d={k:3s}: lim(t=0)={v['limit_t0_m3n']:.4f}, lim(t=0.02)={v['limit_t002_m3n']:.4f}, n=100={v['n100_t002_m3n']:.4f}")


if __name__ == "__main__":
    main()
