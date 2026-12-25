import ATGCS.ExactBlocks
import ATGCS.Basic
import ATGCS.DivisibilityBound
import ATGCS.RankCollapse
import ATGCS.MultipartiteGap
import ATGCS.VLSIHPWL
import ATGCS.AbelianCodes

/-!
# ATGCS — Root Verification Entry & Axiom Audit

Builds the complete formal verification suite for:
  "Arithmetic Tensor Geometry for Quantized and Modular Tensor Computation:
   Sharp Lower Bounds, Multipartite Obstructions, and Machine-Checked Proofs in Lean 4"

Every `#print axioms` statement below certifies that all main theorems depend
ONLY on Lean 4's standard logical kernel (zero `sorry`, zero custom axioms).
-/

#print axioms ATGCS.det_eq_zero_of_rank_rows_gt
#print axioms ATGCS.general_modulus_minor_divisibility
#print axioms ATGCS.spectral_modular_rank_lower_bound
#print axioms ATGCS.effective_rank_kernel_energy_bound
#print axioms ATGCS.effective_rank_zero_loss_spectral
#print axioms ATGCS.collapse_exact_decomposition
#print axioms ATGCS.collapse_frobenius_error_bound
#print axioms ATGCS.collapse_sharpness_matching
#print axioms ATGCS.cut_rank_blindness_ghz_vs_cw
#print axioms ATGCS.atg_finite_n_wire_lower_bound
#print axioms ATGCS.atg_strict_separation_over_cut_bound
#print axioms ATGCS.OR.atg_vlsi_hpwl_equivalence
#print axioms ATGCS.OR.hpwl_upper_tight_rect
#print axioms ATGCS.OR.hpwl_lower_tight_diag
#print axioms ATGCS.OR.width_translation_invariant
#print axioms ATGCS.OR.vlsi_quantized_modular_hpwl_lower_bound
#print axioms ATGCS.abelian_code_goursat_identical
#print axioms ATGCS.abelian_code_goursat_disjoint
#print axioms ATGCS.abelian_code_coset_minor_identity
#print axioms ATGCS.codeSize_eq_proj1_mul_ker2
#print axioms ATGCS.abelian_code_cut_rank_identity
#print axioms ATGCS.parityCode_cut_rank_eq_d

#print axioms ATGCS.used_spec
#print axioms ATGCS.used_le
#print axioms ATGCS.budget_exact
#print axioms ATGCS.divisible_actual
#print axioms ATGCS.budget_regression
#print axioms ATGCS.head_minor
#print axioms ATGCS.head_minimal
