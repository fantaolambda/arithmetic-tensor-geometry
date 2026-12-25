import ATGPlace.OrderedReal
import ATGPlace.TwoDimHPWL
import ATGPlace.ThreeDimHPWL
import ATGPlace.OctilinearCrofton
import ATGPlace.SmoothATG

/-!
# ATGPlace — Root Formal Verification & Kernel Axiom Audit for DAC/ICCAD Paper

Verifies selected geometric lemmas in pure Lean 4.37.1 (`Init` only,
0 `sorry`, 0 custom axioms).
-/

#print axioms ATGPlace.edge_2d_l1_l2
#print axioms ATGPlace.atg_hpwl_2d_equivalence
#print axioms ATGPlace.edge_3d_l1_l2
#print axioms ATGPlace.edge_3d_lower_tight_diag
#print axioms ATGPlace.atg_hpwl_3d_projection_lower_bound
#print axioms ATGPlace.abs_add_plus_abs_sub
#print axioms ATGPlace.octCrofton_eq_octPhysical
#print axioms ATGPlace.edge_octilinear_envelope
#print axioms ATGPlace.atg_octilinear_4_equivalence
#print axioms ATGPlace.smooth_crofton_approximation_bound
#print axioms ATGPlace.four_cOct_le_two
#print axioms ATGPlace.octilinear_quantized_hardware_lower_bound

#print axioms ATGPlace.smooth_two_sided
#print axioms ATGPlace.projection_average_bounds
