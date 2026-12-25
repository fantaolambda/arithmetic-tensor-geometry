# Arithmetic Tensor Geometry (ATG) for Computer Science & VLSI Physical Design

**Author:** Tao Wang (Independent Researcher, Hangzhou, China — `fanf0892@gmail.com` · ORCID: [`0009-0004-9644-5393`](https://orcid.org/0009-0004-9644-5393))

This repository contains the complete, reproducible research artifacts, **Lean 4.37.1** machine-checked proofs (**43 audited declarations, 0 `sorry`, 0 custom axioms**), **Z3** SMT cross-audits (**21/21 passed**), deterministic CUDA GPU mixed-size placement & full-net routing engine, and compiled manuscripts for two companion papers inspired by OpenAI's *Arithmetic Tensor Geometry* (Dec. 2026):

---

## Papers Included

### 1. `ATG-Place` — Routing-Aligned Directional Span Objectives, Formal Geometric Guarantees, and Full-Net GPU Routing Evaluation for Mixed-Size Placement
- **Manuscripts:** [`papers/ATG-Place_IEEE_TCAD.pdf`](papers/ATG-Place_IEEE_TCAD.pdf) (submitted to IEEE TCAD, Dec. 25, 2026) · [`papers/ATG-Place_DAC_6plus1.pdf`](papers/ATG-Place_DAC_6plus1.pdf) (6+1 conference edition) · [`papers/ATG-Place_ZH.pdf`](papers/ATG-Place_ZH.pdf) (Chinese edition)
- **Code & Formal Proofs:** [`ATG-Place/`](ATG-Place/)
- **Key Highlights:**
  - **Theory & Formal Verification:** Unified even-$K$ Crofton directional span family with exact two-pin octilinear equivalence ($K=4$), $\sec(\pi/8) = 1.0824$ multi-pin hull envelope, 3D projection-average separation $[\sqrt{2}/3, 2/3]$, and two-sided smoothing bounds — backed by **14 Lean 4.37.1 declarations** (`Init` only) and **7/7 Z3 checks**.
  - **Deterministic Mixed-Size GPU Placement:** All 10 official ICCAD04 IBM circuits (560,380 movable objects, 3,594 macros, 580,878 nets, 2,274,932 pins) $\times$ 3 paired seeds `{42, 137, 2026}` $\times$ 4 objectives = **120 strictly legal layouts** verified by both internal 5-invariant checking and an independent horizontal strip-sweep verifier (`tol = 1e-5`).
  - **Zero-Sampling Full-Net CUDA Routing (1,560 runs):** Across four capacity protocols and all three seeds, routing-aligned **$K=4$ (ATG-4)** outperforms both WA-HPWL and finer $K=8$ (ATG-8): **$-2.84\%$ EMST**, **$-2.75\%$ OctMST**, **$-12.84\%$ Protocol A Octilinear TOF**, and **$-31.21\%$ budget-matched Protocol B TOF (10/10 unanimous circuit wins)**, at only **$+2.75\%$** GPU global placement overhead.
  - *Note on large binary files:* Raw ICCAD04 Bookshelf benchmarks (`ibm01`–`ibm18`, standard public ICCAD04 suite) and 170 MB `.npz` placement coordinate snapshots are excluded from Git tracking to stay within GitHub size limits; all summary CSVs (`full.csv`, `gpu_edges.csv`, `bootstrap.json`, `legality.json`, `manifest.json`) and complete reproduction scripts are included.

### 2. `ATG-CS` — Arithmetic Tensor Geometry for Quantized & Modular Tensor Computation: Sharp Lower Bounds, Multipartite Obstructions, and Lean 4 Core Verification
- **Manuscripts:** [`papers/ATG-CS_IEEE_TIT.pdf`](papers/ATG-CS_IEEE_TIT.pdf) (submitted to IEEE TIT, Dec. 25, 2026) · [`papers/ATG-CS_ZH.pdf`](papers/ATG-CS_ZH.pdf) (Chinese edition)
- **Code & Formal Proofs:** [`ATG-CS/`](ATG-CS/)
- **Key Highlights:**
  - **General-Modulus Rank Bounds & Exact Wrap-Around Construction:** Extends minor-divisibility rank bounds to arbitrary real matrices, integer denominators $D$, and composite/binary moduli $M \ge 2$ without coprimality; explicit wrap-around construction attains the exact integer lower bound $\lceil r / \lceil r/R \rceil \rceil$ (verified across **63/63 exact integer gadgets**, including the $(6,4,256)$ budget-vs-realized-rank witness).
  - **Multipartite Obstructions & Exact 3-Slice Floor:** Proves the exact un-corrected 3-slice Frobenius error $\sqrt{\max(d-3,0)/d}$ via commuting orthogonal projections and separates fixed-$m$ vs. exponential $m=3^n$ regimes.
  - **Formal Verification & Audits:** **29 Lean 4.37.1 declarations** (`Init` only, 0 `sorry`, 0 custom axioms), **14/14 Z3 checks**, **171/171** converged placement stages (`57/57` feasible, `0.0` repair displacement), and **406/406** exhaustively verified labelled cuts on finite abelian subgroup indicator codes.

---

## Quick Verification & Reproduction

```bash
# 1. Verify all 43 Lean 4.37.1 proofs (0 sorry, 0 custom axioms)
(cd ATG-CS/lean && lake build ATGCS)
(cd ATG-Place/lean && lake build ATGPlace)

# 2. Run all 21 Z3 SMT audits + ATG-CS computational experiments (~60s)
(cd ATG-CS && python experiments/run_all.py)
(cd ATG-Place && python src/z3_dac_audit.py)

# 3. Recompute ATG-Place paired-circuit bootstrap statistics & figures from included full.csv / gpu_edges.csv
(cd ATG-Place && python src/stats.py && python src/make_dac_figures.py)
```

## AI-Assistance Disclosure
AI-assisted coding and writing tools were used during proof drafting, software engineering, and manuscript editing. Every formal theorem claimed as machine-checked is verified by the Lean 4.37.1 kernel and Z3, all computational experiments are reproducibly generated from the accompanying scripts, and the author takes full responsibility for the scientific validity and integrity of these works.
