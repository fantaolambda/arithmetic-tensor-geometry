import ATGPlace.OrderedReal
import ATGPlace.TwoDimHPWL

/-!
# ATGPlace.OctilinearCrofton — Theorem 3: Exact K=4 Octilinear / 2.5D-RDL Crofton–ATG Theorem

Proves from first principles (zero trigonometry, zero integrals, zero `sorry`, zero axioms):
1. **Exact Identity**: For EVERY 2D edge `(dx, dy)`, the K=4 discrete Crofton ATG length
     `ℓ_oct(dx, dy) = (√2 - 1) * (|dx| + |dy| + (|dx + dy| + |dx - dy|) / √2)`
   equals the EXACT physical X-Architecture / 45° RDL routing distance:
     `ℓ_oct(dx, dy) = max(|dx|, |dy|) + (√2 - 1) * min(|dx|, |dy|)`.
2. **Sharp Anisotropy Envelope (`sec(π/8) = √(4 - 2√2) ≈ 1.0824`, a 5× reduction vs 41.42% HPWL!)**:
     `√(dx² + dy²) ≤ ℓ_oct(dx, dy) ≤ √(4 - 2√2) * √(dx² + dy²)`.
3. **Multi-Pin Polygon Theorem**: For EVERY finite planar net with convex hull cycle `P`
   (unimodal projections along `0°, 45°, 90°, 135°`):
     `Δ_ATG(P) ≤ Δ_oct^{(4)}(P) ≤ √(4 - 2√2) * Δ_ATG(P)`.
-/

namespace ATGPlace

section Octilinear

variable {R : Type} [F : OrderedReal R]

/-- Constant `c_oct = √2 - 1 = tan(π/8) ≈ 0.41421356`. -/
def cOct : R := sub (F.sqrt (two (R := R))) F.one

/-- Constant `sec²(π/8) = 4 - 2√2 = 1 + c_oct²`. -/
def secSqPi8 : R := sub (four (R := R)) (F.mul (two (R := R)) (F.sqrt (two (R := R))))

theorem cOct_nonneg : F.le F.zero (cOct (R := R)) :=
  sub_nonneg_of_le one_le_sqrt_two

theorem cOct_mul_add_one : F.mul (cOct (R := R)) (F.add F.one (F.sqrt (two (R := R)))) = F.one := by
  unfold cOct sub
  rw [right_distrib, F.left_distrib, F.left_distrib, mul_one, F.sqrt_sq two zero_le_two,
      neg_mul, neg_mul, F.one_mul, F.one_mul]
  -- (√2 + 2) + (-1 + -√2) = 2 - 1 = 1
  calc F.add (F.add (F.sqrt two) two) (F.add (F.neg F.one) (F.neg (F.sqrt two)))
      = F.add (F.add two (F.neg F.one)) (F.add (F.sqrt two) (F.neg (F.sqrt two))) := by
        rw [F.add_comm (F.sqrt two) two, F.add_assoc, ← F.add_assoc (F.sqrt two),
            F.add_comm (F.sqrt two) (F.neg F.one), F.add_assoc (F.neg F.one),
            ← F.add_assoc two]
    _ = F.add two (F.neg F.one) := by rw [add_right_neg, add_zero]
    _ = F.one := by unfold two; rw [F.add_assoc, add_right_neg, add_zero]

theorem one_add_cOct_sq : F.add F.one (F.mul (cOct (R := R)) (cOct (R := R))) = secSqPi8 (R := R) := by
  unfold cOct secSqPi8 sub
  rw [right_distrib, F.left_distrib, F.left_distrib, F.sqrt_sq two zero_le_two,
      mul_neg, neg_mul, mul_neg, neg_mul, neg_neg, mul_one, F.one_mul, F.one_mul]
  have h2s : F.add (F.neg (F.sqrt (two (R := R)))) (F.neg (F.sqrt (two (R := R)))) =
      F.neg (F.mul (two (R := R)) (F.sqrt (two (R := R)))) := by
    unfold two; rw [right_distrib, F.one_mul, neg_add]
  have h4 : F.add F.one (F.add (two (R := R)) F.one) = four (R := R) := by
    unfold four two; rw [F.add_comm F.one (F.add (F.add F.one F.one) F.one), F.add_assoc]
  calc F.add F.one (F.add (F.add two (F.neg (F.sqrt two))) (F.add (F.neg (F.sqrt two)) F.one))
      = F.add F.one (F.add (F.add two F.one) (F.add (F.neg (F.sqrt two)) (F.neg (F.sqrt two)))) := by
        congr 1
        calc F.add (F.add two (F.neg (F.sqrt two))) (F.add (F.neg (F.sqrt two)) F.one)
            = F.add two (F.add (F.neg (F.sqrt two)) (F.add (F.neg (F.sqrt two)) F.one)) := F.add_assoc _ _ _
          _ = F.add two (F.add F.one (F.add (F.neg (F.sqrt two)) (F.neg (F.sqrt two)))) := by
              congr 1; rw [F.add_comm (F.neg (F.sqrt two)) F.one, ← F.add_assoc,
                           F.add_comm (F.neg (F.sqrt two)) F.one, F.add_assoc]
          _ = F.add (F.add two F.one) (F.add (F.neg (F.sqrt two)) (F.neg (F.sqrt two))) := (F.add_assoc _ _ _).symm
    _ = F.add (F.add F.one (F.add two F.one)) (F.neg (F.mul two (F.sqrt two))) := by
        rw [← F.add_assoc, h2s]
    _ = F.add four (F.neg (F.mul two (F.sqrt two))) := by rw [h4]

theorem secSqPi8_nonneg : F.le F.zero (secSqPi8 (R := R)) := by
  rw [← one_add_cOct_sq]
  exact add_nonneg zero_le_one (sq_nonneg _)

/-- Discrete `K = 4` Crofton–ATG edge length `(√2 - 1) * (|dx| + |dy| + (|dx+dy| + |dx-dy|)/√2)`. -/
noncomputable def octCroftonEdge (dx dy : R) : R :=
  F.mul (cOct (R := R))
    (F.add (F.add (absVal dx) (absVal dy))
           (div (F.add (absVal (F.add dx dy)) (absVal (sub dx dy))) (F.sqrt (two (R := R)))))

/-- Physical X-Architecture / 45° RDL routing distance `max(|dx|,|dy|) + (√2 - 1) * min(|dx|,|dy|)`. -/
noncomputable def octPhysicalEdge (dx dy : R) : R :=
  F.add (rMax (absVal dx) (absVal dy)) (F.mul (cOct (R := R)) (rMin (absVal dx) (absVal dy)))

/-- **Theorem 3a (Exact Identity: K=4 Crofton–ATG = Physical 45° RDL / X-Architecture Routing)**:
    For EVERY 2D edge `(dx, dy)`: `octCroftonEdge dx dy = octPhysicalEdge dx dy`. -/
theorem octCrofton_eq_octPhysical (dx dy : R) :
    octCroftonEdge dx dy = octPhysicalEdge dx dy := by
  unfold octCroftonEdge octPhysicalEdge
  rw [abs_add_plus_abs_sub dx dy, ← rMax_add_rMin (absVal dx) (absVal dy)]
  let M := rMax (absVal dx) (absVal dy)
  let m := rMin (absVal dx) (absVal dy)
  change F.mul (cOct (R := R)) (F.add (F.add M m) (div (F.mul (two (R := R)) M) (F.sqrt (two (R := R))))) =
         F.add M (F.mul (cOct (R := R)) m)
  have h2div : div (F.mul (two (R := R)) M) (F.sqrt (two (R := R))) = F.mul (F.sqrt (two (R := R))) M := by
    unfold div
    have h2eq : F.mul (two (R := R)) (F.inv (F.sqrt (two (R := R)))) = F.sqrt (two (R := R)) := by
      conv => lhs; arg 1; rw [← F.sqrt_sq (two (R := R)) zero_le_two]
      rw [F.mul_assoc, F.mul_inv_cancel (F.sqrt two) (Ne.symm sqrt_two_pos.2), mul_one]
    rw [F.mul_comm two M, F.mul_assoc, h2eq, F.mul_comm]
  rw [h2div]
  have hgroup : F.add (F.add M m) (F.mul (F.sqrt (two (R := R))) M) =
      F.add (F.mul (F.add F.one (F.sqrt (two (R := R)))) M) m := by
    rw [right_distrib, F.one_mul, F.add_comm M m, F.add_assoc, F.add_comm m]
  rw [hgroup, F.left_distrib, ← F.mul_assoc, cOct_mul_add_one, F.one_mul]

/-- **Theorem 3b (Sharp Octilinear Anisotropy Envelope: `1 ≤ ℓ_oct / ℓ_2 ≤ sec(π/8) = √(4 - 2√2) ≈ 1.0824`)**:
    Proves that K=4 Octilinear ATG cuts rotational anisotropy by 5× compared to classical HPWL. -/
theorem edge_octilinear_envelope (dx dy : R) :
    F.le (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy))) (octCroftonEdge dx dy) ∧
    F.le (octCroftonEdge dx dy)
         (F.mul (F.sqrt (secSqPi8 (R := R))) (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy)))) := by
  rw [octCrofton_eq_octPhysical dx dy]
  unfold octPhysicalEdge
  let M := rMax (absVal dx) (absVal dy)
  let m := rMin (absVal dx) (absVal dy)
  let c := cOct (R := R)
  change F.le (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy))) (F.add M (F.mul c m)) ∧
         F.le (F.add M (F.mul c m)) (F.mul (F.sqrt (secSqPi8 (R := R))) (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy))))
  have hM : F.le F.zero M := rMax_nonneg (absVal_nonneg dx) (absVal_nonneg dy)
  have hm : F.le F.zero m := rMin_nonneg (absVal_nonneg dx) (absVal_nonneg dy)
  have hmM : F.le m M := rMin_le_rMax (absVal dx) (absVal dy)
  have hc : F.le F.zero c := cOct_nonneg
  have hoct_nn : F.le F.zero (F.add M (F.mul c m)) := add_nonneg hM (F.mul_nonneg _ _ hc hm)
  have hl2sq_eq : F.add (F.mul dx dx) (F.mul dy dy) = F.add (F.mul M M) (F.mul m m) := by
    rw [← absVal_sq dx, ← absVal_sq dy, rMax_sq_add_rMin_sq]
  have hl2sq_nn : F.le F.zero (F.add (F.mul dx dx) (F.mul dy dy)) :=
    add_nonneg (sq_nonneg dx) (sq_nonneg dy)
  -- Key algebraic identity: c² - 1 = -2 c (since (√2 - 1)² - 1 = 2 - 2√2 = -2(√2 - 1))
  have hc_id : sub (F.mul c c) F.one = F.neg (F.mul (two (R := R)) c) := by
    unfold c cOct sub
    rw [right_distrib, F.left_distrib, F.left_distrib, F.sqrt_sq two zero_le_two,
        mul_neg, neg_mul, mul_neg, neg_mul, neg_neg, mul_one, F.one_mul, F.one_mul]
    rw [F.left_distrib, mul_neg, mul_one, neg_add, neg_neg]
    have h2s : F.add (F.neg (F.sqrt (two (R := R)))) (F.neg (F.sqrt (two (R := R)))) =
        F.neg (F.mul (two (R := R)) (F.sqrt (two (R := R)))) := by
      unfold two; rw [right_distrib, F.one_mul, neg_add]
    calc F.add (F.add (F.add two (F.neg (F.sqrt two))) (F.add (F.neg (F.sqrt two)) F.one)) (F.neg F.one)
        = F.add (F.add two (F.neg (F.sqrt two))) (F.add (F.add (F.neg (F.sqrt two)) F.one) (F.neg F.one)) :=
          F.add_assoc _ _ _
      _ = F.add (F.add two (F.neg (F.sqrt two))) (F.add (F.neg (F.sqrt two)) (F.add F.one (F.neg F.one))) := by
          congr 1; exact F.add_assoc _ _ _
      _ = F.add two (F.add (F.neg (F.sqrt two)) (F.neg (F.sqrt two))) := by
          rw [add_right_neg, add_zero, F.add_assoc]
      _ = F.add (F.neg (F.mul two (F.sqrt two))) two := by rw [h2s, F.add_comm]
  constructor
  · -- Lower bound: √(M² + m²) ≤ M + c m  ⟺  (M + c m)² - (M² + m²) = 2 c m (M - m) ≥ 0
    apply sqrt_le_of_le_sq hl2sq_nn hoct_nn
    rw [hl2sq_eq]
    have hdiff_nn : F.le F.zero (F.mul (F.mul (two (R := R)) c) (F.mul m (sub M m))) :=
      F.mul_nonneg _ _ (F.mul_nonneg _ _ zero_le_two hc) (F.mul_nonneg _ _ hm (sub_nonneg_of_le hmM))
    have hident : sub (F.mul (F.add M (F.mul c m)) (F.add M (F.mul c m)))
                      (F.add (F.mul M M) (F.mul m m)) =
                  F.mul (F.mul (two (R := R)) c) (F.mul m (sub M m)) := by
      have hsq_oct : F.mul (F.add M (F.mul c m)) (F.add M (F.mul c m)) =
          F.add (F.add (F.mul M M) (F.mul (F.mul c c) (F.mul m m)))
                (F.mul (F.mul (two (R := R)) c) (F.mul m M)) := by
        rw [right_distrib, F.left_distrib, F.left_distrib]
        have hcm2 : F.mul (F.mul c m) (F.mul c m) = F.mul (F.mul c c) (F.mul m m) := by
          calc F.mul (F.mul c m) (F.mul c m)
              = F.mul c (F.mul m (F.mul c m)) := F.mul_assoc _ _ _
            _ = F.mul c (F.mul c (F.mul m m)) := by congr 1; rw [← F.mul_assoc, F.mul_comm m c, F.mul_assoc]
            _ = F.mul (F.mul c c) (F.mul m m) := (F.mul_assoc _ _ _).symm
        have hcross : F.add (F.mul M (F.mul c m)) (F.mul (F.mul c m) M) =
            F.mul (F.mul (two (R := R)) c) (F.mul m M) := by
          rw [F.mul_comm M (F.mul c m)]
          have h1 : F.mul (F.mul c m) M = F.mul c (F.mul m M) := F.mul_assoc _ _ _
          rw [h1]; unfold two; rw [right_distrib, F.one_mul, right_distrib]
        rw [hcm2]
        calc F.add (F.add (F.mul M M) (F.mul M (F.mul c m))) (F.add (F.mul (F.mul c m) M) (F.mul (F.mul c c) (F.mul m m)))
            = F.add (F.mul M M) (F.add (F.mul M (F.mul c m)) (F.add (F.mul (F.mul c m) M) (F.mul (F.mul c c) (F.mul m m)))) := F.add_assoc _ _ _
          _ = F.add (F.mul M M) (F.add (F.add (F.mul M (F.mul c m)) (F.mul (F.mul c m) M)) (F.mul (F.mul c c) (F.mul m m))) := by
              congr 1; rw [← F.add_assoc]
          _ = F.add (F.mul M M) (F.add (F.mul (F.mul c c) (F.mul m m)) (F.mul (F.mul two c) (F.mul m M))) := by
              congr 1; rw [hcross, F.add_comm]
          _ = F.add (F.add (F.mul M M) (F.mul (F.mul c c) (F.mul m m))) (F.mul (F.mul two c) (F.mul m M)) := (F.add_assoc _ _ _).symm
      rw [hsq_oct]
      unfold sub at *
      rw [neg_add, F.left_distrib, mul_neg, F.left_distrib, mul_neg]
      have hterm2 : F.add (F.mul (F.mul c c) (F.mul m m)) (F.neg (F.mul m m)) =
          F.neg (F.mul (F.mul (two (R := R)) c) (F.mul m m)) := by
        have hfact : F.add (F.mul (F.mul c c) (F.mul m m)) (F.neg (F.mul m m)) =
            F.mul (F.add (F.mul c c) (F.neg F.one)) (F.mul m m) := by
          rw [right_distrib, neg_mul, F.one_mul]
        rw [hfact, hc_id, neg_mul]
      calc F.add (F.add (F.add (F.mul M M) (F.mul (F.mul c c) (F.mul m m))) (F.mul (F.mul two c) (F.mul m M)))
                 (F.add (F.neg (F.mul M M)) (F.neg (F.mul m m)))
          = F.add (F.mul (F.mul two c) (F.mul m M))
                  (F.add (F.add (F.mul M M) (F.neg (F.mul M M)))
                         (F.add (F.mul (F.mul c c) (F.mul m m)) (F.neg (F.mul m m)))) := by
            rw [F.add_comm (F.add (F.mul M M) _) (F.mul (F.mul two c) _), F.add_assoc]
            congr 1
            calc F.add (F.add (F.mul M M) (F.mul (F.mul c c) (F.mul m m))) (F.add (F.neg (F.mul M M)) (F.neg (F.mul m m)))
                = F.add (F.mul M M) (F.add (F.mul (F.mul c c) (F.mul m m)) (F.add (F.neg (F.mul M M)) (F.neg (F.mul m m)))) := F.add_assoc _ _ _
              _ = F.add (F.mul M M) (F.add (F.neg (F.mul M M)) (F.add (F.mul (F.mul c c) (F.mul m m)) (F.neg (F.mul m m)))) := by
                  congr 1; rw [← F.add_assoc, F.add_comm (F.mul (F.mul c c) _) (F.neg (F.mul M M)), F.add_assoc]
              _ = F.add (F.add (F.mul M M) (F.neg (F.mul M M))) (F.add (F.mul (F.mul c c) (F.mul m m)) (F.neg (F.mul m m))) := (F.add_assoc _ _ _).symm
        _ = F.add (F.mul (F.mul two c) (F.mul m M)) (F.neg (F.mul (F.mul two c) (F.mul m m))) := by
            rw [add_right_neg, F.zero_add, hterm2]
    rw [← hident] at hdiff_nn
    exact le_of_sub_nonneg hdiff_nn
  · -- Upper bound: M + c m ≤ √(1 + c²) * √(M² + m²)  ⟺  (1 + c²)(M² + m²) - (M + c m)² = (c M - m)² ≥ 0
    have hrhs_nn : F.le F.zero (F.mul (F.sqrt (secSqPi8 (R := R))) (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy)))) :=
      F.mul_nonneg _ _ (F.sqrt_nonneg _ secSqPi8_nonneg) (F.sqrt_nonneg _ hl2sq_nn)
    apply le_of_sq_le_sq hoct_nn hrhs_nn
    have hrhs_sq : F.mul (F.mul (F.sqrt (secSqPi8 (R := R))) (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy))))
                         (F.mul (F.sqrt (secSqPi8 (R := R))) (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy)))) =
        F.mul (F.add F.one (F.mul c c)) (F.add (F.mul M M) (F.mul m m)) := by
      have hrearr : ∀ u v : R, F.mul (F.mul u v) (F.mul u v) = F.mul (F.mul u u) (F.mul v v) := by
        intro u v
        calc F.mul (F.mul u v) (F.mul u v) = F.mul u (F.mul v (F.mul u v)) := F.mul_assoc _ _ _
          _ = F.mul u (F.mul u (F.mul v v)) := by congr 1; rw [← F.mul_assoc, F.mul_comm v u, F.mul_assoc]
          _ = F.mul (F.mul u u) (F.mul v v) := (F.mul_assoc _ _ _).symm
      rw [hrearr, F.sqrt_sq _ secSqPi8_nonneg, F.sqrt_sq _ hl2sq_nn, ← one_add_cOct_sq, hl2sq_eq]
    rw [hrhs_sq]
    have hcs := sq_nonneg (sub (F.mul c M) m)
    have hcs_id : F.mul (sub (F.mul c M) m) (sub (F.mul c M) m) =
        sub (F.mul (F.add F.one (F.mul c c)) (F.add (F.mul M M) (F.mul m m)))
            (F.mul (F.add M (F.mul c m)) (F.add M (F.mul c m))) := by
      -- Prove both sides simplify to (c²M² + m²) - 2 c M m
      have hl : F.mul (sub (F.mul c M) m) (sub (F.mul c M) m) =
          F.add (F.add (F.mul (F.mul c c) (F.mul M M)) (F.mul m m))
                (F.neg (F.add (F.mul (F.mul c M) m) (F.mul (F.mul c M) m))) := by
        unfold sub
        rw [right_distrib, F.left_distrib, F.left_distrib, mul_neg, neg_mul, mul_neg, neg_mul,
            neg_neg, F.mul_comm m (F.mul c M), neg_add]
        have hcM2 : F.mul (F.mul c M) (F.mul c M) = F.mul (F.mul c c) (F.mul M M) := by
          calc F.mul (F.mul c M) (F.mul c M) = F.mul c (F.mul M (F.mul c M)) := F.mul_assoc _ _ _
            _ = F.mul c (F.mul c (F.mul M M)) := by congr 1; rw [← F.mul_assoc, F.mul_comm M c, F.mul_assoc]
            _ = F.mul (F.mul c c) (F.mul M M) := (F.mul_assoc _ _ _).symm
        rw [hcM2]
        calc F.add (F.add (F.mul (F.mul c c) (F.mul M M)) (F.neg (F.mul (F.mul c M) m)))
                   (F.add (F.neg (F.mul (F.mul c M) m)) (F.mul m m))
            = F.add (F.mul (F.mul c c) (F.mul M M))
                    (F.add (F.neg (F.mul (F.mul c M) m)) (F.add (F.neg (F.mul (F.mul c M) m)) (F.mul m m))) := F.add_assoc _ _ _
          _ = F.add (F.mul (F.mul c c) (F.mul M M))
                    (F.add (F.mul m m) (F.add (F.neg (F.mul (F.mul c M) m)) (F.neg (F.mul (F.mul c M) m)))) := by
              congr 1; rw [F.add_comm (F.neg (F.mul (F.mul c M) m)) (F.mul m m), ← F.add_assoc,
                           F.add_comm (F.neg (F.mul (F.mul c M) m)) (F.mul m m), F.add_assoc]
          _ = F.add (F.add (F.mul (F.mul c c) (F.mul M M)) (F.mul m m))
                    (F.add (F.neg (F.mul (F.mul c M) m)) (F.neg (F.mul (F.mul c M) m))) := (F.add_assoc _ _ _).symm
      have hr : sub (F.mul (F.add F.one (F.mul c c)) (F.add (F.mul M M) (F.mul m m)))
                    (F.mul (F.add M (F.mul c m)) (F.add M (F.mul c m))) =
          F.add (F.add (F.mul (F.mul c c) (F.mul M M)) (F.mul m m))
                (F.neg (F.add (F.mul (F.mul c M) m) (F.mul (F.mul c M) m))) := by
        unfold sub
        rw [right_distrib, F.one_mul, F.left_distrib (F.mul c c)]
        rw [right_distrib, F.left_distrib, F.left_distrib]
        have hcm2 : F.mul (F.mul c m) (F.mul c m) = F.mul (F.mul c c) (F.mul m m) := by
          calc F.mul (F.mul c m) (F.mul c m) = F.mul c (F.mul m (F.mul c m)) := F.mul_assoc _ _ _
            _ = F.mul c (F.mul c (F.mul m m)) := by congr 1; rw [← F.mul_assoc, F.mul_comm m c, F.mul_assoc]
            _ = F.mul (F.mul c c) (F.mul m m) := (F.mul_assoc _ _ _).symm
        have hmcm : F.mul M (F.mul c m) = F.mul (F.mul c M) m := by
          rw [← F.mul_assoc, F.mul_comm M c]
        have hcmm : F.mul (F.mul c m) M = F.mul (F.mul c M) m := by
          rw [F.mul_assoc, F.mul_comm m M, ← F.mul_assoc]
        rw [hcm2, hmcm, hcmm]
        let A := F.mul M M; let B := F.mul m m
        let C := F.mul (F.mul c c) (F.mul M M); let D := F.mul (F.mul c c) (F.mul m m)
        let E := F.mul (F.mul c M) m
        rw [neg_add, neg_add, neg_add]
        change F.add (F.add (F.add A B) (F.add C D)) (F.add (F.add (F.neg A) (F.neg E)) (F.add (F.neg E) (F.neg D))) =
               F.add (F.add C B) (F.neg (F.add E E))
        -- (A + B) + (C + D) + ((-A + -E) + (-E + -D)) = (C + B) + -(E + E)
        calc F.add (F.add (F.add A B) (F.add C D)) (F.add (F.add (F.neg A) (F.neg E)) (F.add (F.neg E) (F.neg D)))
            = F.add (F.add (F.add A (F.neg A)) (F.add D (F.neg D)))
                    (F.add (F.add C B) (F.add (F.neg E) (F.neg E))) := by
              -- Regroup cleanly: cancel A with -A, D with -D
              have hP : F.add (F.add A B) (F.add C D) = F.add (F.add A D) (F.add C B) := by
                calc F.add (F.add A B) (F.add C D)
                    = F.add A (F.add B (F.add C D)) := F.add_assoc _ _ _
                  _ = F.add A (F.add D (F.add C B)) := by
                      congr 1; rw [F.add_comm C D, ← F.add_assoc, F.add_comm B D, F.add_assoc, F.add_comm B C]
                  _ = F.add (F.add A D) (F.add C B) := (F.add_assoc _ _ _).symm
              have hQ : F.add (F.add (F.neg A) (F.neg E)) (F.add (F.neg E) (F.neg D)) =
                        F.add (F.add (F.neg A) (F.neg D)) (F.add (F.neg E) (F.neg E)) := by
                calc F.add (F.add (F.neg A) (F.neg E)) (F.add (F.neg E) (F.neg D))
                    = F.add (F.neg A) (F.add (F.neg E) (F.add (F.neg E) (F.neg D))) := F.add_assoc _ _ _
                  _ = F.add (F.neg A) (F.add (F.neg D) (F.add (F.neg E) (F.neg E))) := by
                      congr 1; rw [F.add_comm (F.neg E) (F.neg D), ← F.add_assoc,
                                   F.add_comm (F.neg E) (F.neg D), F.add_assoc]
                  _ = F.add (F.add (F.neg A) (F.neg D)) (F.add (F.neg E) (F.neg E)) := (F.add_assoc _ _ _).symm
              rw [hP, hQ]
              calc F.add (F.add (F.add A D) (F.add C B)) (F.add (F.add (F.neg A) (F.neg D)) (F.add (F.neg E) (F.neg E)))
                  = F.add (F.add (F.add A D) (F.add (F.neg A) (F.neg D))) (F.add (F.add C B) (F.add (F.neg E) (F.neg E))) := by
                    rw [F.add_assoc, ← F.add_assoc (F.add C B), F.add_comm (F.add C B) (F.add (F.neg A) (F.neg D)),
                        F.add_assoc (F.add (F.neg A) (F.neg D)), ← F.add_assoc]
                _ = F.add (F.add (F.add A (F.neg A)) (F.add D (F.neg D))) (F.add (F.add C B) (F.add (F.neg E) (F.neg E))) := by
                    congr 1
                    rw [F.add_assoc, ← F.add_assoc D, F.add_comm D (F.neg A), F.add_assoc (F.neg A), ← F.add_assoc]
          _ = F.add (F.add C B) (F.neg (F.add E E)) := by
              rw [add_right_neg, add_right_neg, F.zero_add, F.zero_add, ← neg_add]
      rw [hl, hr]
    rw [hcs_id] at hcs
    exact le_of_sub_nonneg hcs

/-- Closed convex hull polygon with unimodal projections along all 4 octilinear axes (`0°, 45°, 90°, 135°`). -/
structure ConvexHullOct (R : Type) [F : OrderedReal R] (k : Nat) extends ConvexHull2D R k where
  spanPlus : R
  spanMinus : R
  h_plus : rSum (fun i => absVal (F.add (dx i) (dy i))) = F.mul (two (R := R)) spanPlus
  h_minus : rSum (fun i => absVal (sub (dx i) (dy i))) = F.mul (two (R := R)) spanMinus

/-- Normalized `K = 4` Octilinear Crofton–ATG wirelength for a multi-pin net:
    `Δ_oct^{(4)}(P) = (√2 - 1) * (HPWL(P) + (span(x+y) + span(x-y)) / √2)`. -/
def deltaOct4 {k : Nat} (P : ConvexHullOct R k) : R :=
  F.mul (cOct (R := R))
    (F.add (hpwl2D P.toConvexHull2D) (div (F.add P.spanPlus P.spanMinus) (F.sqrt (two (R := R)))))

/-- **Theorem 3c (Multi-Pin K=4 Octilinear ATG Envelope)**:
    For EVERY finite planar multi-pin net with convex hull cycle `P`:
      `Δ_ATG(P) ≤ Δ_oct^{(4)}(P) ≤ sec(π/8) * Δ_ATG(P)`
    where `sec(π/8) = √(4 - 2√2) ≈ 1.0824` (5× lower anisotropy than HPWL's `√2 ≈ 1.4142`). -/
theorem atg_octilinear_4_equivalence {k : Nat} (P : ConvexHullOct R k) :
    F.le (deltaATG2D P.toConvexHull2D) (deltaOct4 P) ∧
    F.le (deltaOct4 P) (F.mul (F.sqrt (secSqPi8 (R := R))) (deltaATG2D P.toConvexHull2D)) := by
  have hsum_oct : rSum (fun i => octCroftonEdge (P.dx i) (P.dy i)) =
      F.mul (two (R := R)) (deltaOct4 P) := by
    unfold octCroftonEdge deltaOct4
    rw [rSum_mul_left, rSum_add, rSum_add, P.h_x, P.h_y]
    have hdiv_sum : rSum (fun i => div (F.add (absVal (F.add (P.dx i) (P.dy i))) (absVal (sub (P.dx i) (P.dy i))))
                                       (F.sqrt (two (R := R)))) =
        F.mul (two (R := R)) (div (F.add P.spanPlus P.spanMinus) (F.sqrt (two (R := R)))) := by
      unfold div
      rw [rSum_mul_right, rSum_add, P.h_plus, P.h_minus, ← F.left_distrib, F.mul_assoc]
    rw [hdiv_sum, ← F.left_distrib, ← F.left_distrib]
    rw [← F.mul_assoc, F.mul_comm (cOct (R := R)) (two (R := R)), F.mul_assoc]; rfl
  have hinv2 := inv_nonneg_of_pos (zero_lt_two (R := R))
  constructor
  · have hsum := rSum_le_rSum (fun i => (edge_octilinear_envelope (P.dx i) (P.dy i)).1)
    rw [hsum_oct] at hsum
    have hmul := mul_le_mul_of_nonneg_right hinv2 hsum
    have hrhs : F.mul (F.mul (two (R := R)) (deltaOct4 P)) (F.inv (two (R := R))) = deltaOct4 P := by
      rw [F.mul_comm two, F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), mul_one]
    rw [hrhs] at hmul; exact hmul
  · have hsum := rSum_le_rSum (fun i => (edge_octilinear_envelope (P.dx i) (P.dy i)).2)
    rw [hsum_oct, rSum_mul_left] at hsum
    have hmul := mul_le_mul_of_nonneg_right hinv2 hsum
    have hlhs : F.mul (F.mul (two (R := R)) (deltaOct4 P)) (F.inv (two (R := R))) = deltaOct4 P := by
      rw [F.mul_comm two, F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), mul_one]
    rw [hlhs] at hmul
    unfold deltaATG2D div at *
    rw [F.mul_assoc] at hmul; exact hmul

end Octilinear
end ATGPlace
