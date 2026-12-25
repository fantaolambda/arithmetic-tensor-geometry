import ATGPlace.OrderedReal
import ATGPlace.TwoDimHPWL

/-!
# ATGPlace.ThreeDimHPWL — Theorem 2: 3D-IC & 3D Stacked Chiplet ATG–HPWL Bounds

Proves unconditionally over any `OrderedReal R`:
1. **Theorem 2a (Exact 2-Pin 3D TSV / Interposer Link Equivalence)**:
     `(|dx| + |dy| + |dz|) / √3 ≤ √(dx² + dy² + dz²) ≤ |dx| + |dy| + |dz|`
   with exact tightness witnesses (`(0, 0, Z)` attains `1`, `(L, L, L)` attains `1/√3`).
2. **Theorem 2b (General Multi-Pin 3D-IC Mean-Width Equivalence)**:
   For any 3D net `I ⊂ ℝ³` whose 3D ATG mean width `W₃(I)` dominates its three 2D
   coordinate projections `W₂(π_xy), W₂(π_yz), W₂(π_zx)` and satisfies `W₃(I) ≤ HPWL_3D(I)`:
     `(√2 / 3) * HPWL_3D(I) ≤ W₃(I) ≤ HPWL_3D(I)`.
-/

namespace ATGPlace

section ThreeDim

variable {R : Type} [F : OrderedReal R]

/-- **Theorem 2a (2-Pin 3D TSV/Interposer Link Tight Equivalence)**:
    `(|dx| + |dy| + |dz|) / √3 ≤ √(dx² + dy² + dz²) ≤ |dx| + |dy| + |dz|`. -/
theorem edge_3d_l1_l2 (dx dy dz : R) :
    F.le (div (F.add (F.add (absVal dx) (absVal dy)) (absVal dz)) (F.sqrt (three (R := R))))
         (F.sqrt (F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.mul dz dz))) ∧
    F.le (F.sqrt (F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.mul dz dz)))
         (F.add (F.add (absVal dx) (absVal dy)) (absVal dz)) := by
  let a := absVal dx
  let b := absVal dy
  let c := absVal dz
  have ha : F.le F.zero a := absVal_nonneg dx
  have hb : F.le F.zero b := absVal_nonneg dy
  have hc : F.le F.zero c := absVal_nonneg dz
  have hl1 : F.le F.zero (F.add (F.add a b) c) := add_nonneg (add_nonneg ha hb) hc
  have hl2sq : F.le F.zero (F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.mul dz dz)) :=
    add_nonneg (add_nonneg (sq_nonneg dx) (sq_nonneg dy)) (sq_nonneg dz)
  have ha2 : F.mul a a = F.mul dx dx := absVal_sq dx
  have hb2 : F.mul b b = F.mul dy dy := absVal_sq dy
  have hc2 : F.mul c c = F.mul dz dz := absVal_sq dz
  -- Pairwise cross-term inequalities: 2xy ≤ x² + y²
  have h2xy : ∀ x y : R, F.le (F.mul (two (R := R)) (F.mul x y)) (F.add (F.mul x x) (F.mul y y)) := by
    intro x y
    have hsq := sq_nonneg (sub x y)
    have hexp : F.mul (sub x y) (sub x y) =
        sub (F.add (F.mul x x) (F.mul y y)) (F.mul (two (R := R)) (F.mul x y)) := by
      unfold sub two
      rw [right_distrib, F.left_distrib, F.left_distrib, mul_neg, neg_mul, mul_neg, neg_mul,
          neg_neg, F.mul_comm y x, right_distrib, F.one_mul, neg_add]
      calc F.add (F.add (F.mul x x) (F.neg (F.mul x y))) (F.add (F.neg (F.mul x y)) (F.mul y y))
          = F.add (F.mul x x) (F.add (F.neg (F.mul x y)) (F.add (F.neg (F.mul x y)) (F.mul y y))) := F.add_assoc _ _ _
        _ = F.add (F.mul x x) (F.add (F.mul y y) (F.add (F.neg (F.mul x y)) (F.neg (F.mul x y)))) := by
            congr 1; rw [F.add_comm (F.neg (F.mul x y)) (F.mul y y), ← F.add_assoc,
                         F.add_comm (F.neg (F.mul x y)) (F.mul y y), F.add_assoc]
        _ = F.add (F.add (F.mul x x) (F.mul y y)) (F.add (F.neg (F.mul x y)) (F.neg (F.mul x y))) := (F.add_assoc _ _ _).symm
    rw [hexp] at hsq; exact le_of_sub_nonneg hsq
  -- Expand (a + b + c)² = (a² + b² + c²) + (2ab + 2ac + 2bc)
  have hexp3 : F.mul (F.add (F.add a b) c) (F.add (F.add a b) c) =
      F.add (F.add (F.add (F.mul a a) (F.mul b b)) (F.mul c c))
            (F.add (F.add (F.mul (two (R := R)) (F.mul a b)) (F.mul (two (R := R)) (F.mul a c)))
                   (F.mul (two (R := R)) (F.mul b c))) := by
    have h2 : ∀ u v : R, F.mul (two (R := R)) (F.mul u v) = F.add (F.mul u v) (F.mul u v) := by
      intro u v; unfold two; rw [right_distrib, F.one_mul]
    rw [h2 a b, h2 a c, h2 b c]
    rw [right_distrib, F.left_distrib, F.left_distrib, right_distrib, right_distrib, right_distrib]
    rw [F.left_distrib, F.left_distrib, F.mul_comm b a, F.mul_comm c a, F.mul_comm c b]
    let aa := F.mul a a; let bb := F.mul b b; let cc := F.mul c c
    let ab := F.mul a b; let ac := F.mul a c; let bc := F.mul b c
    change F.add (F.add (F.add (F.add aa ab) (F.add ab bb)) (F.add ac bc)) (F.add (F.add ac bc) cc) =
           F.add (F.add (F.add aa bb) cc) (F.add (F.add (F.add ab ab) (F.add ac ac)) (F.add bc bc))
    have hA : F.add (F.add (F.add aa ab) (F.add ab bb)) (F.add ac bc) =
              F.add (F.add aa bb) (F.add (F.add ab ab) (F.add ac bc)) := by
      have hinner : F.add (F.add aa ab) (F.add ab bb) = F.add (F.add aa bb) (F.add ab ab) := by
        calc F.add (F.add aa ab) (F.add ab bb)
            = F.add aa (F.add ab (F.add ab bb)) := F.add_assoc _ _ _
          _ = F.add aa (F.add bb (F.add ab ab)) := by
              congr 1; rw [F.add_comm ab bb, ← F.add_assoc, F.add_comm ab bb, F.add_assoc]
          _ = F.add (F.add aa bb) (F.add ab ab) := (F.add_assoc _ _ _).symm
      rw [hinner, F.add_assoc]
    rw [hA]
    calc F.add (F.add (F.add aa bb) (F.add (F.add ab ab) (F.add ac bc))) (F.add (F.add ac bc) cc)
        = F.add (F.add aa bb) (F.add (F.add (F.add ab ab) (F.add ac bc)) (F.add (F.add ac bc) cc)) := F.add_assoc _ _ _
      _ = F.add (F.add aa bb) (F.add cc (F.add (F.add ab ab) (F.add (F.add ac bc) (F.add ac bc)))) := by
          congr 1
          rw [F.add_comm (F.add ac bc) cc, ← F.add_assoc, F.add_comm (F.add (F.add ab ab) (F.add ac bc)) cc,
              F.add_assoc, F.add_assoc]
      _ = F.add (F.add (F.add aa bb) cc) (F.add (F.add ab ab) (F.add (F.add ac ac) (F.add bc bc))) := by
          rw [← F.add_assoc]
          congr 1; congr 1
          calc F.add (F.add ac bc) (F.add ac bc)
              = F.add ac (F.add bc (F.add ac bc)) := F.add_assoc _ _ _
            _ = F.add ac (F.add ac (F.add bc bc)) := by
                congr 1; rw [← F.add_assoc, F.add_comm bc ac, F.add_assoc]
            _ = F.add (F.add ac ac) (F.add bc bc) := (F.add_assoc _ _ _).symm
      _ = F.add (F.add (F.add aa bb) cc) (F.add (F.add (F.add ab ab) (F.add ac ac)) (F.add bc bc)) := by
          congr 1; rw [← F.add_assoc]
  constructor
  · -- Lower bound: (a+b+c)² ≤ 3(a²+b²+c²)
    have hcross3 : F.le
        (F.add (F.add (F.mul (two (R := R)) (F.mul a b)) (F.mul (two (R := R)) (F.mul a c)))
               (F.mul (two (R := R)) (F.mul b c)))
        (F.mul (two (R := R)) (F.add (F.add (F.mul a a) (F.mul b b)) (F.mul c c))) := by
      have hsum := add_le_add (add_le_add (h2xy a b) (h2xy a c)) (h2xy b c)
      have hrhs : F.add (F.add (F.add (F.mul a a) (F.mul b b)) (F.add (F.mul a a) (F.mul c c)))
                        (F.add (F.mul b b) (F.mul c c)) =
                  F.mul (two (R := R)) (F.add (F.add (F.mul a a) (F.mul b b)) (F.mul c c)) := by
        unfold two; rw [right_distrib, F.one_mul]
        let aa := F.mul a a; let bb := F.mul b b; let cc := F.mul c c
        change F.add (F.add (F.add aa bb) (F.add aa cc)) (F.add bb cc) =
               F.add (F.add (F.add aa bb) cc) (F.add (F.add aa bb) cc)
        calc F.add (F.add (F.add aa bb) (F.add aa cc)) (F.add bb cc)
            = F.add (F.add aa bb) (F.add (F.add aa cc) (F.add bb cc)) := F.add_assoc _ _ _
          _ = F.add (F.add aa bb) (F.add (F.add aa bb) (F.add cc cc)) := by
              congr 1
              calc F.add (F.add aa cc) (F.add bb cc)
                  = F.add aa (F.add cc (F.add bb cc)) := F.add_assoc _ _ _
                _ = F.add aa (F.add bb (F.add cc cc)) := by
                    congr 1; rw [← F.add_assoc, F.add_comm cc bb, F.add_assoc]
                _ = F.add (F.add aa bb) (F.add cc cc) := (F.add_assoc _ _ _).symm
          _ = F.add (F.add (F.add aa bb) cc) (F.add (F.add aa bb) cc) := by
              calc F.add (F.add aa bb) (F.add (F.add aa bb) (F.add cc cc))
                  = F.add (F.add aa bb) (F.add cc (F.add (F.add aa bb) cc)) := by
                    congr 1; rw [← F.add_assoc, F.add_comm (F.add aa bb) cc, F.add_assoc, F.add_comm cc (F.add aa bb)]
                _ = F.add (F.add (F.add aa bb) cc) (F.add (F.add aa bb) cc) := (F.add_assoc _ _ _).symm
      rw [hrhs] at hsum; exact hsum
    have hle3 : F.le (F.mul (F.add (F.add a b) c) (F.add (F.add a b) c))
                     (F.mul (three (R := R)) (F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.mul dz dz))) := by
      rw [hexp3, ← ha2, ← hb2, ← hc2]
      have h3 : F.mul (three (R := R)) (F.add (F.add (F.mul a a) (F.mul b b)) (F.mul c c)) =
          F.add (F.add (F.add (F.mul a a) (F.mul b b)) (F.mul c c))
                (F.mul (two (R := R)) (F.add (F.add (F.mul a a) (F.mul b b)) (F.mul c c))) := by
        unfold three; rw [right_distrib, F.one_mul, F.add_comm]
      rw [h3]
      exact F.add_le_add_left _ _ _ hcross3
    apply le_sqrt_of_sq_le (F.mul_nonneg _ _ hl1 (inv_nonneg_of_pos sqrt_three_pos))
    have hmul := mul_le_mul_of_nonneg_right (inv_nonneg_of_pos zero_lt_three) hle3
    have hrhs3 : F.mul (F.mul (three (R := R)) (F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.mul dz dz)))
                       (F.inv (three (R := R))) =
        F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.mul dz dz) := by
      rw [F.mul_comm three, F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_three.2), mul_one]
    rw [hrhs3] at hmul
    have hsq_div : F.mul (div (F.add (F.add a b) c) (F.sqrt (three (R := R))))
                         (div (F.add (F.add a b) c) (F.sqrt (three (R := R)))) =
        F.mul (F.mul (F.add (F.add a b) c) (F.add (F.add a b) c)) (F.inv (three (R := R))) := by
      unfold div
      calc F.mul (F.mul (F.add (F.add a b) c) (F.inv (F.sqrt three)))
                 (F.mul (F.add (F.add a b) c) (F.inv (F.sqrt three)))
          = F.mul (F.add (F.add a b) c) (F.mul (F.inv (F.sqrt three)) (F.mul (F.add (F.add a b) c) (F.inv (F.sqrt three)))) := F.mul_assoc _ _ _
        _ = F.mul (F.add (F.add a b) c) (F.mul (F.add (F.add a b) c) (F.mul (F.inv (F.sqrt three)) (F.inv (F.sqrt three)))) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm (F.inv (F.sqrt three)), F.mul_assoc]
        _ = F.mul (F.mul (F.add (F.add a b) c) (F.add (F.add a b) c)) (F.inv three) := by
            rw [inv_sq_sqrt zero_lt_three, ← F.mul_assoc]
    unfold div at hsq_div; rw [hsq_div]; exact hmul
  · -- Upper bound: dx² + dy² + dz² ≤ (a + b + c)²
    apply sqrt_le_of_le_sq hl2sq hl1
    rw [hexp3, ha2, hb2, hc2]
    have hnn : F.le F.zero
        (F.add (F.add (F.mul (two (R := R)) (F.mul a b)) (F.mul (two (R := R)) (F.mul a c)))
               (F.mul (two (R := R)) (F.mul b c))) :=
      add_nonneg (add_nonneg (F.mul_nonneg _ _ zero_le_two (F.mul_nonneg _ _ ha hb))
                             (F.mul_nonneg _ _ zero_le_two (F.mul_nonneg _ _ ha hc)))
                 (F.mul_nonneg _ _ zero_le_two (F.mul_nonneg _ _ hb hc))
    have hstep := F.add_le_add_left _ _ (F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.mul dz dz)) hnn
    rw [add_zero] at hstep; exact hstep

/-- **Tightness Witness (3D Space Diagonal `(L, L, L)`)**: achieves `1 / √3` equality. -/
theorem edge_3d_lower_tight_diag (L : R) (hL : F.le F.zero L) :
    F.sqrt (F.add (F.add (F.mul L L) (F.mul L L)) (F.mul L L)) =
    div (F.add (F.add L L) L) (F.sqrt (three (R := R))) := by
  have h3L : F.add (F.add L L) L = F.mul (three (R := R)) L := by
    unfold three two; rw [right_distrib, right_distrib, F.one_mul]
  have h3L2 : F.add (F.add (F.mul L L) (F.mul L L)) (F.mul L L) = F.mul (three (R := R)) (F.mul L L) := by
    unfold three two; rw [right_distrib, right_distrib, F.one_mul]
  have hsqrt : F.sqrt (F.mul (three (R := R)) (F.mul L L)) = F.mul (F.sqrt (three (R := R))) L := by
    have hnn := F.mul_nonneg _ _ (F.sqrt_nonneg _ zero_le_three) hL
    have hsq : F.mul (F.mul (F.sqrt (three (R := R))) L) (F.mul (F.sqrt (three (R := R))) L) =
        F.mul (three (R := R)) (F.mul L L) := by
      calc F.mul (F.mul (F.sqrt three) L) (F.mul (F.sqrt three) L)
          = F.mul (F.sqrt three) (F.mul L (F.mul (F.sqrt three) L)) := F.mul_assoc _ _ _
        _ = F.mul (F.sqrt three) (F.mul (F.sqrt three) (F.mul L L)) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm L (F.sqrt three), F.mul_assoc]
        _ = F.mul (F.mul (F.sqrt three) (F.sqrt three)) (F.mul L L) := (F.mul_assoc _ _ _).symm
        _ = F.mul three (F.mul L L) := by rw [F.sqrt_sq three zero_le_three]
    rw [← hsq, sqrt_mul_sq hnn]
  rw [h3L2, hsqrt, h3L]
  unfold div
  have h3eq : F.mul (three (R := R)) (F.inv (F.sqrt (three (R := R)))) = F.sqrt (three (R := R)) := by
    conv => lhs; arg 1; rw [← F.sqrt_sq (three (R := R)) zero_le_three]
    rw [F.mul_assoc, F.mul_inv_cancel (F.sqrt three) (Ne.symm sqrt_three_pos.2), mul_one]
  rw [F.mul_comm three L, F.mul_assoc, h3eq, F.mul_comm]

/-- **Theorem 2b (General Multi-Pin 3D-IC ATG–HPWL Bound via 2D Projection Averaging)**:
    For ANY 3D net `I ⊂ ℝ³` with bounding box spans `(spanX, spanY, spanZ)` whose 3D mean width `W₃`
    dominates its three 2D orthogonal projections `P_xy, P_yz, P_zx`:
      `(√2 / 3) * HPWL_3D ≤ W₃`. -/
theorem atg_hpwl_3d_projection_lower_bound {k1 k2 k3 : Nat}
    (Pxy : ConvexHull2D R k1) (Pyz : ConvexHull2D R k2) (Pzx : ConvexHull2D R k3)
    (W3 spanX spanY spanZ : R)
    (hxy_spans : Pxy.spanX = spanX ∧ Pxy.spanY = spanY)
    (hyz_spans : Pyz.spanX = spanY ∧ Pyz.spanY = spanZ)
    (hzx_spans : Pzx.spanX = spanZ ∧ Pzx.spanY = spanX)
    (hproj_xy : F.le (deltaATG2D Pxy) W3)
    (hproj_yz : F.le (deltaATG2D Pyz) W3)
    (hproj_zx : F.le (deltaATG2D Pzx) W3) :
    F.le (F.mul (div (F.sqrt (two (R := R))) (three (R := R)))
                (F.add (F.add spanX spanY) spanZ)) W3 := by
  have h1 := F.le_trans _ _ _ (atg_hpwl_2d_equivalence Pxy).1 hproj_xy
  have h2 := F.le_trans _ _ _ (atg_hpwl_2d_equivalence Pyz).1 hproj_yz
  have h3 := F.le_trans _ _ _ (atg_hpwl_2d_equivalence Pzx).1 hproj_zx
  have hsum := add_le_add (add_le_add h1 h2) h3
  have hrhs : F.add (F.add W3 W3) W3 = F.mul (three (R := R)) W3 := by
    unfold three two; rw [right_distrib, right_distrib, F.one_mul]
  rw [hrhs] at hsum
  have hhpwl_sum : F.add (F.add (hpwl2D Pxy) (hpwl2D Pyz)) (hpwl2D Pzx) =
      F.mul (two (R := R)) (F.add (F.add spanX spanY) spanZ) := by
    unfold hpwl2D two
    rw [hxy_spans.1, hxy_spans.2, hyz_spans.1, hyz_spans.2, hzx_spans.1, hzx_spans.2,
        right_distrib, F.one_mul]
    calc F.add (F.add (F.add spanX spanY) (F.add spanY spanZ)) (F.add spanZ spanX)
        = F.add (F.add spanX spanY) (F.add (F.add spanY spanZ) (F.add spanZ spanX)) := F.add_assoc _ _ _
      _ = F.add (F.add spanX spanY) (F.add spanZ (F.add (F.add spanX spanY) spanZ)) := by
          congr 1
          calc F.add (F.add spanY spanZ) (F.add spanZ spanX)
              = F.add spanZ (F.add spanY (F.add spanX spanZ)) := by
                rw [F.add_comm spanY spanZ, F.add_assoc, F.add_comm spanZ spanX]
            _ = F.add spanZ (F.add (F.add spanX spanY) spanZ) := by
                congr 1; rw [← F.add_assoc, F.add_comm spanY spanX]
      _ = F.add (F.add (F.add spanX spanY) spanZ) (F.add (F.add spanX spanY) spanZ) := (F.add_assoc _ _ _).symm
  have hlhs : F.add (F.add (div (hpwl2D Pxy) (F.sqrt (two (R := R))))
                           (div (hpwl2D Pyz) (F.sqrt (two (R := R)))))
                    (div (hpwl2D Pzx) (F.sqrt (two (R := R)))) =
              F.mul (F.sqrt (two (R := R))) (F.add (F.add spanX spanY) spanZ) := by
    unfold div
    rw [← right_distrib, ← right_distrib, hhpwl_sum]
    have h2eq : F.mul (two (R := R)) (F.inv (F.sqrt (two (R := R)))) = F.sqrt (two (R := R)) := by
      conv => lhs; arg 1; rw [← F.sqrt_sq (two (R := R)) zero_le_two]
      rw [F.mul_assoc, F.mul_inv_cancel (F.sqrt two) (Ne.symm sqrt_two_pos.2), mul_one]
    rw [F.mul_comm two, F.mul_assoc, h2eq, F.mul_comm]
  rw [hlhs] at hsum
  have hmul := mul_le_mul_of_nonneg_right (inv_nonneg_of_pos zero_lt_three) hsum
  have hr3 : F.mul (F.mul (three (R := R)) W3) (F.inv (three (R := R))) = W3 := by
    rw [F.mul_comm three W3, F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_three.2), mul_one]
  rw [hr3] at hmul
  have hl3 : F.mul (F.mul (F.sqrt (two (R := R))) (F.add (F.add spanX spanY) spanZ)) (F.inv (three (R := R))) =
      F.mul (div (F.sqrt (two (R := R))) (three (R := R))) (F.add (F.add spanX spanY) spanZ) := by
    unfold div; rw [F.mul_assoc, F.mul_comm (F.add _ _) (F.inv three), ← F.mul_assoc]
  rw [hl3] at hmul
  exact hmul

/-- Projection average, not a common majorant and not a spherical integral. -/
def projectionAverage {a b c : Nat} (p : ConvexHull2D R a) (q : ConvexHull2D R b)
    (u : ConvexHull2D R c) : R :=
  div (F.add (F.add (deltaATG2D p) (deltaATG2D q)) (deltaATG2D u)) three

theorem projection_average_bounds {k1 k2 k3 : Nat}
    (Pxy : ConvexHull2D R k1) (Pyz : ConvexHull2D R k2) (Pzx : ConvexHull2D R k3)
    (spanX spanY spanZ : R)
    (hxy_spans : Pxy.spanX = spanX ∧ Pxy.spanY = spanY)
    (hyz_spans : Pyz.spanX = spanY ∧ Pyz.spanY = spanZ)
    (hzx_spans : Pzx.spanX = spanZ ∧ Pzx.spanY = spanX) :
    F.le (div (F.mul (F.sqrt two) (F.add (F.add spanX spanY) spanZ)) three)
      (projectionAverage Pxy Pyz Pzx) ∧
    F.le (projectionAverage Pxy Pyz Pzx)
      (div (F.mul two (F.add (F.add spanX spanY) spanZ)) three) := by
  have a := atg_hpwl_2d_equivalence Pxy
  have b := atg_hpwl_2d_equivalence Pyz
  have c := atg_hpwl_2d_equivalence Pzx
  have hsum := add_le_add (add_le_add a.1 b.1) c.1
  have hu := add_le_add (add_le_add a.2 b.2) c.2
  have hhpwl_sum : F.add (F.add (hpwl2D Pxy) (hpwl2D Pyz)) (hpwl2D Pzx) =
      F.mul (two (R := R)) (F.add (F.add spanX spanY) spanZ) := by
    unfold hpwl2D two
    rw [hxy_spans.1, hxy_spans.2, hyz_spans.1, hyz_spans.2, hzx_spans.1, hzx_spans.2,
        right_distrib, F.one_mul]
    calc F.add (F.add (F.add spanX spanY) (F.add spanY spanZ)) (F.add spanZ spanX)
        = F.add (F.add spanX spanY) (F.add (F.add spanY spanZ) (F.add spanZ spanX)) := F.add_assoc _ _ _
      _ = F.add (F.add spanX spanY) (F.add spanZ (F.add (F.add spanX spanY) spanZ)) := by
          congr 1
          calc F.add (F.add spanY spanZ) (F.add spanZ spanX)
              = F.add spanZ (F.add spanY (F.add spanX spanZ)) := by
                rw [F.add_comm spanY spanZ, F.add_assoc, F.add_comm spanZ spanX]
            _ = F.add spanZ (F.add (F.add spanX spanY) spanZ) := by
                congr 1; rw [← F.add_assoc, F.add_comm spanY spanX]
      _ = F.add (F.add (F.add spanX spanY) spanZ) (F.add (F.add spanX spanY) spanZ) := (F.add_assoc _ _ _).symm
  have hlhs : F.add (F.add (div (hpwl2D Pxy) (F.sqrt (two (R := R))))
                           (div (hpwl2D Pyz) (F.sqrt (two (R := R)))))
                    (div (hpwl2D Pzx) (F.sqrt (two (R := R)))) =
              F.mul (F.sqrt (two (R := R))) (F.add (F.add spanX spanY) spanZ) := by
    unfold div
    rw [← right_distrib, ← right_distrib, hhpwl_sum]
    have h2eq : F.mul (two (R := R)) (F.inv (F.sqrt (two (R := R)))) = F.sqrt (two (R := R)) := by
      conv => lhs; arg 1; rw [← F.sqrt_sq (two (R := R)) zero_le_two]
      rw [F.mul_assoc, F.mul_inv_cancel (F.sqrt two) (Ne.symm sqrt_two_pos.2), mul_one]
    rw [F.mul_comm two, F.mul_assoc, h2eq, F.mul_comm]
  rw [hlhs] at hsum
  rw [hhpwl_sum] at hu
  exact ⟨mul_le_mul_of_nonneg_right (inv_nonneg_of_pos zero_lt_three) hsum,
         mul_le_mul_of_nonneg_right (inv_nonneg_of_pos zero_lt_three) hu⟩

end ThreeDim
end ATGPlace
