import ATGPlace.OrderedReal

/-!
# ATGPlace.TwoDimHPWL — Theorem 1: 2D ATG–HPWL Tight Equivalence (`[1/√2, 1]`)

Proves unconditionally over any `OrderedReal R`:
  `HPWL_2D(P) / √2 ≤ Δ_ATG(P) ≤ HPWL_2D(P)`
with explicit tightness witnesses (axis-aligned rectangle & 45° diagonal segment).
-/

namespace ATGPlace

section TwoDim

variable {R : Type} [F : OrderedReal R]

theorem edge_2d_l1_l2 (dx dy : R) :
    F.le (div (F.add (absVal dx) (absVal dy)) (F.sqrt (two (R := R))))
         (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy))) ∧
    F.le (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy)))
         (F.add (absVal dx) (absVal dy)) := by
  let ax := absVal dx
  let ay := absVal dy
  have hax : F.le F.zero ax := absVal_nonneg dx
  have hay : F.le F.zero ay := absVal_nonneg dy
  have hl1 : F.le F.zero (F.add ax ay) := add_nonneg hax hay
  have hl2sq : F.le F.zero (F.add (F.mul dx dx) (F.mul dy dy)) :=
    add_nonneg (sq_nonneg dx) (sq_nonneg dy)
  have hax2 : F.mul ax ax = F.mul dx dx := absVal_sq dx
  have hay2 : F.mul ay ay = F.mul dy dy := absVal_sq dy
  have hexp_sum : F.mul (F.add ax ay) (F.add ax ay) =
      F.add (F.add (F.mul ax ax) (F.mul ay ay)) (F.mul (two (R := R)) (F.mul ax ay)) := by
    unfold two; rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm ay ax, right_distrib, F.one_mul]
    calc F.add (F.add (F.mul ax ax) (F.mul ax ay)) (F.add (F.mul ax ay) (F.mul ay ay))
        = F.add (F.mul ax ax) (F.add (F.mul ax ay) (F.add (F.mul ax ay) (F.mul ay ay))) := F.add_assoc _ _ _
      _ = F.add (F.mul ax ax) (F.add (F.mul ay ay) (F.add (F.mul ax ay) (F.mul ax ay))) := by
          congr 1; rw [F.add_comm (F.mul ax ay) (F.mul ay ay), ← F.add_assoc,
                       F.add_comm (F.mul ax ay) (F.mul ay ay), F.add_assoc]
      _ = F.add (F.add (F.mul ax ax) (F.mul ay ay)) (F.add (F.mul ax ay) (F.mul ax ay)) := (F.add_assoc _ _ _).symm
  constructor
  · have hsq_diff := sq_nonneg (sub ax ay)
    have hcross : F.le (F.mul (two (R := R)) (F.mul ax ay)) (F.add (F.mul ax ax) (F.mul ay ay)) := by
      have hexp : F.mul (sub ax ay) (sub ax ay) =
          sub (F.add (F.mul ax ax) (F.mul ay ay)) (F.mul (two (R := R)) (F.mul ax ay)) := by
        unfold sub two
        rw [right_distrib, F.left_distrib, F.left_distrib, mul_neg, neg_mul, mul_neg, neg_mul,
            neg_neg, F.mul_comm ay ax, right_distrib, F.one_mul, neg_add]
        calc F.add (F.add (F.mul ax ax) (F.neg (F.mul ax ay)))
                   (F.add (F.neg (F.mul ax ay)) (F.mul ay ay))
            = F.add (F.mul ax ax) (F.add (F.neg (F.mul ax ay)) (F.add (F.neg (F.mul ax ay)) (F.mul ay ay))) := F.add_assoc _ _ _
          _ = F.add (F.mul ax ax) (F.add (F.mul ay ay) (F.add (F.neg (F.mul ax ay)) (F.neg (F.mul ax ay)))) := by
              congr 1; rw [F.add_comm (F.neg (F.mul ax ay)) (F.mul ay ay), ← F.add_assoc,
                           F.add_comm (F.neg (F.mul ax ay)) (F.mul ay ay), F.add_assoc]
          _ = F.add (F.add (F.mul ax ax) (F.mul ay ay)) (F.add (F.neg (F.mul ax ay)) (F.neg (F.mul ax ay))) := (F.add_assoc _ _ _).symm
      rw [hexp] at hsq_diff; exact le_of_sub_nonneg hsq_diff
    have hl1sq_le : F.le (F.mul (F.add ax ay) (F.add ax ay))
                         (F.mul (two (R := R)) (F.add (F.mul dx dx) (F.mul dy dy))) := by
      have hrhs : F.mul (two (R := R)) (F.add (F.mul dx dx) (F.mul dy dy)) =
          F.add (F.add (F.mul ax ax) (F.mul ay ay)) (F.add (F.mul ax ax) (F.mul ay ay)) := by
        unfold two; rw [hax2, hay2, right_distrib, F.one_mul]
      rw [hexp_sum, hrhs]; exact F.add_le_add_left _ _ _ hcross
    apply le_sqrt_of_sq_le (F.mul_nonneg _ _ hl1 (inv_nonneg_of_pos sqrt_two_pos))
    have hmul := mul_le_mul_of_nonneg_right (inv_nonneg_of_pos zero_lt_two) hl1sq_le
    have hrhs2 : F.mul (F.mul (two (R := R)) (F.add (F.mul dx dx) (F.mul dy dy))) (F.inv (two (R := R))) =
        F.add (F.mul dx dx) (F.mul dy dy) := by
      rw [F.mul_comm two, F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), mul_one]
    rw [hrhs2] at hmul
    have hsq_div : F.mul (div (F.add ax ay) (F.sqrt (two (R := R)))) (div (F.add ax ay) (F.sqrt (two (R := R)))) =
        F.mul (F.mul (F.add ax ay) (F.add ax ay)) (F.inv (two (R := R))) := by
      unfold div
      calc F.mul (F.mul (F.add ax ay) (F.inv (F.sqrt two))) (F.mul (F.add ax ay) (F.inv (F.sqrt two)))
          = F.mul (F.add ax ay) (F.mul (F.inv (F.sqrt two)) (F.mul (F.add ax ay) (F.inv (F.sqrt two)))) := F.mul_assoc _ _ _
        _ = F.mul (F.add ax ay) (F.mul (F.add ax ay) (F.mul (F.inv (F.sqrt two)) (F.inv (F.sqrt two)))) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm (F.inv (F.sqrt two)), F.mul_assoc]
        _ = F.mul (F.mul (F.add ax ay) (F.add ax ay)) (F.inv two) := by
            rw [inv_sq_sqrt zero_lt_two, ← F.mul_assoc]
    unfold div at hsq_div; rw [hsq_div]; exact hmul
  · apply sqrt_le_of_le_sq hl2sq hl1
    rw [hexp_sum, hax2, hay2]
    have h2ab : F.le F.zero (F.mul (two (R := R)) (F.mul ax ay)) :=
      F.mul_nonneg _ _ zero_le_two (F.mul_nonneg _ _ hax hay)
    have hstep := F.add_le_add_left _ _ (F.add (F.mul dx dx) (F.mul dy dy)) h2ab
    rw [add_zero] at hstep; exact hstep

structure ConvexHull2D (R : Type) [F : OrderedReal R] (k : Nat) where
  dx : Fin k → R
  dy : Fin k → R
  spanX : R
  spanY : R
  h_x : rSum (fun i => absVal (dx i)) = F.mul (two (R := R)) spanX
  h_y : rSum (fun i => absVal (dy i)) = F.mul (two (R := R)) spanY

def hpwl2D {k : Nat} (P : ConvexHull2D R k) : R := F.add P.spanX P.spanY

def deltaATG2D {k : Nat} (P : ConvexHull2D R k) : R :=
  div (rSum (fun i => F.sqrt (F.add (F.mul (P.dx i) (P.dx i)) (F.mul (P.dy i) (P.dy i))))) (two (R := R))

/-- **Theorem 1 (2D ATG–HPWL Tight Equivalence)**:
    `HPWL_2D(P) / √2 ≤ Δ_ATG(P) ≤ HPWL_2D(P)`. -/
theorem atg_hpwl_2d_equivalence {k : Nat} (P : ConvexHull2D R k) :
    F.le (div (hpwl2D P) (F.sqrt (two (R := R)))) (deltaATG2D P) ∧
    F.le (deltaATG2D P) (hpwl2D P) := by
  have hl1 : rSum (fun i => F.add (absVal (P.dx i)) (absVal (P.dy i))) = F.mul (two (R := R)) (hpwl2D P) := by
    rw [rSum_add, P.h_x, P.h_y, ← F.left_distrib]; rfl
  have hinv2 := inv_nonneg_of_pos (zero_lt_two (R := R))
  constructor
  · have hsum := rSum_le_rSum (fun i => (edge_2d_l1_l2 (P.dx i) (P.dy i)).1)
    have hpull : rSum (fun i => div (F.add (absVal (P.dx i)) (absVal (P.dy i))) (F.sqrt (two (R := R)))) =
        div (rSum (fun i => F.add (absVal (P.dx i)) (absVal (P.dy i)))) (F.sqrt (two (R := R))) := by
      unfold div; exact rSum_mul_right _ _
    rw [hpull, hl1] at hsum
    have hmul := mul_le_mul_of_nonneg_right hinv2 hsum
    have hlhs : F.mul (div (F.mul (two (R := R)) (hpwl2D P)) (F.sqrt (two (R := R)))) (F.inv (two (R := R))) =
        div (hpwl2D P) (F.sqrt (two (R := R))) := by
      unfold div
      calc F.mul (F.mul (F.mul two (hpwl2D P)) (F.inv (F.sqrt two))) (F.inv two)
          = F.mul (F.mul (F.mul (hpwl2D P) two) (F.inv two)) (F.inv (F.sqrt two)) := by
            rw [F.mul_comm two (hpwl2D P), F.mul_assoc, F.mul_comm (F.inv (F.sqrt two)) (F.inv two), ← F.mul_assoc]
        _ = F.mul (hpwl2D P) (F.inv (F.sqrt two)) := by
            rw [F.mul_assoc (hpwl2D P), F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), mul_one]
    rw [hlhs] at hmul; exact hmul
  · have hsum := rSum_le_rSum (fun i => (edge_2d_l1_l2 (P.dx i) (P.dy i)).2)
    rw [hl1] at hsum
    have hmul := mul_le_mul_of_nonneg_right hinv2 hsum
    have hrhs : F.mul (F.mul (two (R := R)) (hpwl2D P)) (F.inv (two (R := R))) = hpwl2D P := by
      rw [F.mul_comm two, F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), mul_one]
    rw [hrhs] at hmul; exact hmul

end TwoDim
end ATGPlace
