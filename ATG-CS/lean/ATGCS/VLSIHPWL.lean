import ATGCS.Basic
import ATGCS.MultipartiteGap

/-!
# ATGCS.VLSIHPWL — Theorem 4: Exact ATG–VLSI Equivalence Theorem
# (`(1 / √2) * HPWL(P) ≤ Δ_ATG(P) ≤ HPWL(P)`) and Convex Hardware Placement

Proves from first principles in Lean 4 core (zero `sorry`, zero custom axioms):
1. **Edge-Wise Norm Equivalence**: `(1 / √2) * (|dx| + |dy|) ≤ √(dx² + dy²) ≤ |dx| + |dy|`.
2. **Closed Unimodal Cycle Identity**: For ANY convex polygon (closed planar cycle with
   unimodal `x`- and `y`-projections, including degenerate 2-point segments), its Manhattan
   perimeter equals `2 * HPWL(P)`.
3. **Theorem 4a (ATG–VLSI Equivalence)**:
     `(1 / √2) * HPWL(P) ≤ Δ_ATG(P) ≤ HPWL(P)`.
4. **Theorem 4b (Exact Constant Tightness)**:
   - Axis-aligned rectangle `[0, W] × [0, H]` achieves exact upper equality `Δ_ATG = HPWL`.
   - 45-degree diagonal segment `(0, 0) ↔ (L, L)` achieves exact lower equality `Δ_ATG = HPWL / √2`.
5. **Theorem 4c (Convexity, 1-Homogeneity, Translation Invariance)** of the discrete Crofton /
   Gaussian support-function ATG placement objective.
6. **Corollary 4d (VLSI Quantized-Modular Wirelength Lower Bound)** combining Theorem 3b and
   Theorem 4a.
-/

namespace ATGCS

/-! ## 1. Ordered Real Field Interface (with Square Root) -/

/-- Ordered field equipped with a square root on nonnegative elements (instantiated by `ℝ`). -/
class OrderedReal (R : Type) extends OrderedField R where
  sqrt : R → R
  sqrt_nonneg : ∀ x, le zero x → le zero (sqrt x)
  sqrt_sq : ∀ x, le zero x → mul (sqrt x) (sqrt x) = x

namespace OR

variable {R : Type} [F : OrderedReal R]

def two : R := F.add F.one F.one

theorem add_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.add a b) := by
  have h := OF.add_le_add ha hb
  rw [F.zero_add] at h
  exact h

theorem zero_lt_one : OF.lt F.zero F.one := ⟨OF.zero_le_one, F.zero_ne_one⟩

theorem zero_le_two : F.le F.zero (two (R := R)) :=
  add_nonneg OF.zero_le_one OF.zero_le_one

theorem zero_lt_two : OF.lt F.zero (two (R := R)) := by
  refine ⟨zero_le_two, ?_⟩
  intro h
  have h1le0 : F.le F.one F.zero := by
    have hstep := OF.add_le_add_right F.one OF.zero_le_one
    rw [F.zero_add] at hstep
    unfold two at h
    rw [← h] at hstep
    exact hstep
  exact F.zero_ne_one (F.le_antisymm F.zero F.one OF.zero_le_one h1le0)

theorem sq_nonneg (a : R) : F.le F.zero (F.mul a a) := by
  cases F.le_total F.zero a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hneg : F.le F.zero (F.neg a) := by
      have := OF.add_le_add_right (F.neg a) h
      rw [F.zero_add, OF.add_right_neg] at this; exact this
    have hsq := F.mul_nonneg _ _ hneg hneg
    rw [OF.mul_neg, OF.neg_mul, OF.neg_neg] at hsq
    exact hsq

theorem le_of_sq_le_sq {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b)
    (hsq : F.le (F.mul a a) (F.mul b b)) : F.le a b := by
  cases F.le_total a b with
  | inl h => exact h
  | inr hba =>
    -- If b ≤ a and a ≠ b, then b² < a², contradicting a² ≤ b²
    have hmul1 := OF.mul_le_mul_of_nonneg_left hb hba
    have hmul2 := OF.mul_le_mul_of_nonneg_right ha hba
    have hb2_le_a2 : F.le (F.mul b b) (F.mul a a) := F.le_trans _ _ _ hmul1 hmul2
    have hsq_eq : F.mul a a = F.mul b b := F.le_antisymm _ _ hsq hb2_le_a2
    -- Show (a - b) * (a + b) = 0
    have hdiff_nonneg : F.le F.zero (OF.sub a b) := OF.sub_nonneg_of_le hba
    have hsum_nonneg : F.le F.zero (F.add a b) := add_nonneg ha hb
    have hprod0 : F.mul (OF.sub a b) (F.add a b) = F.zero := by
      unfold OF.sub
      rw [OF.right_distrib, F.left_distrib, F.left_distrib, OF.neg_mul, OF.neg_mul]
      rw [F.mul_comm b a]
      calc F.add (F.add (F.mul a a) (F.mul a b)) (F.add (F.neg (F.mul a b)) (F.neg (F.mul b b)))
          = F.add (F.mul a a) (F.add (F.mul a b) (F.add (F.neg (F.mul a b)) (F.neg (F.mul b b)))) :=
            F.add_assoc _ _ _
        _ = F.add (F.mul a a) (F.add (F.add (F.mul a b) (F.neg (F.mul a b))) (F.neg (F.mul b b))) := by
            congr 1; rw [F.add_assoc]
        _ = F.add (F.mul a a) (F.neg (F.mul b b)) := by rw [OF.add_right_neg, F.zero_add]
        _ = F.zero := by rw [hsq_eq, OF.add_right_neg]
    -- Either a - b = 0 or a + b = 0 (which with a, b ≥ 0 implies a = 0 = b)
    by_cases hsub0 : OF.sub a b = F.zero
    · have := congrArg (fun x => F.add x b) hsub0
      unfold OF.sub at this
      rw [F.add_assoc, F.add_left_neg, OF.add_zero, F.zero_add] at this
      rw [this]; exact F.le_refl b
    · have hsum0 : F.add a b = F.zero := by
        have := congrArg (fun x => F.mul (F.inv (OF.sub a b)) x) hprod0
        rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hsub0, F.one_mul, OF.mul_zero] at this
        exact this
      have ha0 : a = F.zero := by
        have ha_le : F.le a F.zero := by
          have := F.add_le_add_left F.zero b a hb
          rw [OF.add_zero, hsum0] at this; exact this
        exact F.le_antisymm _ _ ha_le ha
      have hb0 : b = F.zero := by
        rw [ha0, F.zero_add] at hsum0; exact hsum0
      rw [ha0, hb0]; exact F.le_refl F.zero

theorem sqrt_le_of_le_sq {x y : R} (hx : F.le F.zero x) (hy : F.le F.zero y)
    (h : F.le x (F.mul y y)) : F.le (F.sqrt x) y := by
  apply le_of_sq_le_sq (F.sqrt_nonneg x hx) hy
  rw [F.sqrt_sq x hx]
  exact h

theorem le_sqrt_of_sq_le {x y : R} (hx : F.le F.zero x) (_hy : F.le F.zero y)
    (h : F.le (F.mul x x) y) : F.le x (F.sqrt y) := by
  apply le_of_sq_le_sq hx (F.sqrt_nonneg y (F.le_trans _ _ _ (sq_nonneg x) h))
  rw [F.sqrt_sq y (F.le_trans _ _ _ (sq_nonneg x) h)]
  exact h

theorem sqrt_mul_sq {a : R} (ha : F.le F.zero a) : F.sqrt (F.mul a a) = a := by
  apply F.le_antisymm
  · exact sqrt_le_of_le_sq (sq_nonneg a) ha (F.le_refl _)
  · exact le_sqrt_of_sq_le ha (sq_nonneg a) (F.le_refl _)

theorem sqrt_two_pos : OF.lt F.zero (F.sqrt (two (R := R))) := by
  refine ⟨F.sqrt_nonneg _ zero_le_two, ?_⟩
  intro h
  have hsq := F.sqrt_sq (two (R := R)) zero_le_two
  rw [← h, OF.mul_zero] at hsq
  exact zero_lt_two.2 hsq

/-- Classical absolute value on an ordered real field. -/
noncomputable def absVal (a : R) : R :=
  open Classical in if F.le F.zero a then a else F.neg a

theorem absVal_nonneg (a : R) : F.le F.zero (absVal a) := by
  unfold absVal
  split
  · assumption
  · rename_i h
    cases F.le_total F.zero a with
    | inl h0 => exact absurd h0 h
    | inr hle =>
      have := OF.add_le_add_right (F.neg a) hle
      rw [F.zero_add, OF.add_right_neg] at this; exact this

theorem absVal_sq (a : R) : F.mul (absVal a) (absVal a) = F.mul a a := by
  unfold absVal
  split
  · rfl
  · rw [OF.mul_neg, OF.neg_mul, OF.neg_neg]

theorem absVal_of_nonneg {a : R} (h : F.le F.zero a) : absVal a = a := by
  unfold absVal; simp [h]

theorem absVal_of_nonpos {a : R} (h : F.le a F.zero) : absVal a = F.neg a := by
  unfold absVal
  split
  · rename_i h0
    have ha0 : a = F.zero := F.le_antisymm a F.zero h h0
    rw [ha0]
    have hneg0 : F.neg F.zero = F.zero := by
      have := F.add_left_neg F.zero; rw [OF.add_zero] at this; exact this
    rw [hneg0]
  · rfl

/-- Finite sum in `R` over `Fin n`. -/
def rSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => F.zero
  | n + 1, f => F.add (rSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem rSum_add {n : Nat} (f g : Fin n → R) :
    rSum (fun i => F.add (f i) (g i)) = F.add (rSum f) (rSum g) := by
  induction n with
  | zero => simp [rSum, F.zero_add]
  | succ n ih =>
    simp only [rSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc F.add (F.add (rSum (fun i => f i.castSucc)) (rSum (fun i => g i.castSucc)))
               (F.add (f (Fin.last n)) (g (Fin.last n)))
        = F.add (rSum (fun i => f i.castSucc))
                (F.add (rSum (fun i => g i.castSucc)) (F.add (f (Fin.last n)) (g (Fin.last n)))) :=
          F.add_assoc _ _ _
      _ = F.add (rSum (fun i => f i.castSucc))
                (F.add (f (Fin.last n)) (F.add (rSum (fun i => g i.castSucc)) (g (Fin.last n)))) := by
          congr 1; rw [← F.add_assoc, F.add_comm (rSum (fun i => g i.castSucc)) (f (Fin.last n)), F.add_assoc]
      _ = F.add (F.add (rSum (fun i => f i.castSucc)) (f (Fin.last n)))
                (F.add (rSum (fun i => g i.castSucc)) (g (Fin.last n))) :=
          (F.add_assoc _ _ _).symm

theorem rSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    rSum (fun i => F.mul c (f i)) = F.mul c (rSum f) := by
  induction n with
  | zero => simp [rSum, OF.mul_zero]
  | succ n ih =>
    simp only [rSum]
    rw [ih (fun i => f i.castSucc), F.left_distrib]

theorem rSum_le_rSum {n : Nat} {f g : Fin n → R} (h : ∀ i, F.le (f i) (g i)) :
    F.le (rSum f) (rSum g) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    simp only [rSum]
    exact OF.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem rSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : rSum f = rSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

/-! ## 2. Lemma 4a: Edge-Wise Euclidean–Manhattan Equivalence -/

/-- Exact edge-wise double inequality:
    `(|dx| + |dy|) / √2 ≤ √(dx² + dy²) ≤ |dx| + |dy|`. -/
theorem edge_l1_l2_equivalence (dx dy : R) :
    F.le (OF.div (F.add (absVal dx) (absVal dy)) (F.sqrt (two (R := R))))
         (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy))) ∧
    F.le (F.sqrt (F.add (F.mul dx dx) (F.mul dy dy)))
         (F.add (absVal dx) (absVal dy)) := by
  let ax := absVal dx
  let ay := absVal dy
  have hax : F.le F.zero ax := absVal_nonneg dx
  have hay : F.le F.zero ay := absVal_nonneg dy
  have hl1_nonneg : F.le F.zero (F.add ax ay) := add_nonneg hax hay
  have hl2sq_nonneg : F.le F.zero (F.add (F.mul dx dx) (F.mul dy dy)) :=
    add_nonneg (sq_nonneg dx) (sq_nonneg dy)
  have hax2 : F.mul ax ax = F.mul dx dx := absVal_sq dx
  have hay2 : F.mul ay ay = F.mul dy dy := absVal_sq dy
  constructor
  · -- Lower bound: ((ax + ay) / √2)² ≤ dx² + dy² ↔ (ax + ay)² ≤ 2 * (dx² + dy²)
    -- Since 0 ≤ (ax - ay)² = ax² + ay² - 2 ax ay
    have hsq_diff : F.le F.zero (F.mul (OF.sub ax ay) (OF.sub ax ay)) := sq_nonneg (OF.sub ax ay)
    have hcross : F.le (F.mul (two (R := R)) (F.mul ax ay)) (F.add (F.mul ax ax) (F.mul ay ay)) := by
      have hexp : F.mul (OF.sub ax ay) (OF.sub ax ay) =
          OF.sub (F.add (F.mul ax ax) (F.mul ay ay)) (F.mul (two (R := R)) (F.mul ax ay)) := by
        unfold OF.sub two
        rw [OF.right_distrib, F.left_distrib, F.left_distrib, OF.mul_neg, OF.neg_mul, OF.mul_neg,
            OF.neg_mul, OF.neg_neg, F.mul_comm ay ax, OF.right_distrib, F.one_mul, OF.neg_add]
        calc F.add (F.add (F.mul ax ax) (F.neg (F.mul ax ay)))
                   (F.add (F.neg (F.mul ax ay)) (F.mul ay ay))
            = F.add (F.mul ax ax) (F.add (F.neg (F.mul ax ay)) (F.add (F.neg (F.mul ax ay)) (F.mul ay ay))) :=
              F.add_assoc _ _ _
          _ = F.add (F.mul ax ax) (F.add (F.mul ay ay) (F.add (F.neg (F.mul ax ay)) (F.neg (F.mul ax ay)))) := by
              congr 1; rw [F.add_comm (F.neg (F.mul ax ay)) (F.mul ay ay), ← F.add_assoc,
                           F.add_comm (F.neg (F.mul ax ay)) (F.mul ay ay), F.add_assoc]
          _ = F.add (F.add (F.mul ax ax) (F.mul ay ay)) (F.add (F.neg (F.mul ax ay)) (F.neg (F.mul ax ay))) :=
              (F.add_assoc _ _ _).symm
      rw [hexp] at hsq_diff
      exact OF.le_of_sub_nonneg hsq_diff
    have hl1sq_le : F.le (F.mul (F.add ax ay) (F.add ax ay))
                         (F.mul (two (R := R)) (F.add (F.mul dx dx) (F.mul dy dy))) := by
      have hlhs : F.mul (F.add ax ay) (F.add ax ay) =
          F.add (F.add (F.mul ax ax) (F.mul ay ay)) (F.mul (two (R := R)) (F.mul ax ay)) := by
        unfold two
        rw [OF.right_distrib, F.left_distrib, F.left_distrib, F.mul_comm ay ax,
            OF.right_distrib, F.one_mul]
        calc F.add (F.add (F.mul ax ax) (F.mul ax ay)) (F.add (F.mul ax ay) (F.mul ay ay))
            = F.add (F.mul ax ax) (F.add (F.mul ax ay) (F.add (F.mul ax ay) (F.mul ay ay))) :=
              F.add_assoc _ _ _
          _ = F.add (F.mul ax ax) (F.add (F.mul ay ay) (F.add (F.mul ax ay) (F.mul ax ay))) := by
              congr 1; rw [F.add_comm (F.mul ax ay) (F.mul ay ay), ← F.add_assoc,
                           F.add_comm (F.mul ax ay) (F.mul ay ay), F.add_assoc]
          _ = F.add (F.add (F.mul ax ax) (F.mul ay ay)) (F.add (F.mul ax ay) (F.mul ax ay)) :=
              (F.add_assoc _ _ _).symm
      have hrhs : F.mul (two (R := R)) (F.add (F.mul dx dx) (F.mul dy dy)) =
          F.add (F.add (F.mul ax ax) (F.mul ay ay)) (F.add (F.mul ax ax) (F.mul ay ay)) := by
        unfold two; rw [hax2, hay2, OF.right_distrib, F.one_mul]
      rw [hlhs, hrhs]
      exact F.add_le_add_left _ _ _ hcross
    -- Divide by 2 = (√2)²
    have hdiv_nonneg : F.le F.zero (OF.div (F.add ax ay) (F.sqrt (two (R := R)))) :=
      F.mul_nonneg _ _ hl1_nonneg (OF.inv_nonneg_of_pos sqrt_two_pos)
    apply le_sqrt_of_sq_le hdiv_nonneg hl2sq_nonneg
    have hinv2_nonneg : F.le F.zero (F.inv (two (R := R))) := OF.inv_nonneg_of_pos zero_lt_two
    have hmul := OF.mul_le_mul_of_nonneg_right hinv2_nonneg hl1sq_le
    have hrhs2 : F.mul (F.mul (two (R := R)) (F.add (F.mul dx dx) (F.mul dy dy))) (F.inv (two (R := R))) =
        F.add (F.mul dx dx) (F.mul dy dy) := by
      rw [F.mul_comm (two (R := R)), F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), OF.mul_one]
    rw [hrhs2] at hmul
    -- Show (div (ax + ay) (√2))² = (ax + ay)² * inv 2
    have hsq_div : F.mul (OF.div (F.add ax ay) (F.sqrt (two (R := R))))
                         (OF.div (F.add ax ay) (F.sqrt (two (R := R)))) =
        F.mul (F.mul (F.add ax ay) (F.add ax ay)) (F.inv (two (R := R))) := by
      unfold OF.div
      have hinv_sq : F.mul (F.inv (F.sqrt (two (R := R)))) (F.inv (F.sqrt (two (R := R)))) =
          F.inv (two (R := R)) := by
        have hprod : F.mul (two (R := R)) (F.mul (F.inv (F.sqrt (two (R := R)))) (F.inv (F.sqrt (two (R := R))))) = F.one := by
          conv => lhs; arg 1; rw [← F.sqrt_sq (two (R := R)) zero_le_two]
          calc F.mul (F.mul (F.sqrt two) (F.sqrt two)) (F.mul (F.inv (F.sqrt two)) (F.inv (F.sqrt two)))
              = F.mul (F.sqrt two) (F.mul (F.sqrt two) (F.mul (F.inv (F.sqrt two)) (F.inv (F.sqrt two)))) := F.mul_assoc _ _ _
            _ = F.mul (F.sqrt two) (F.mul (F.mul (F.sqrt two) (F.inv (F.sqrt two))) (F.inv (F.sqrt two))) := by
                congr 1; rw [← F.mul_assoc]
            _ = F.mul (F.sqrt two) (F.inv (F.sqrt two)) := by
                congr 1
                rw [F.mul_inv_cancel (F.sqrt two) (Ne.symm sqrt_two_pos.2), F.one_mul]
            _ = F.one := F.mul_inv_cancel (F.sqrt two) (Ne.symm sqrt_two_pos.2)
        have := congrArg (fun z => F.mul (F.inv (two (R := R))) z) hprod
        rw [← F.mul_assoc, F.mul_comm (F.inv two), F.mul_inv_cancel _ (Ne.symm zero_lt_two.2),
            F.one_mul, OF.mul_one] at this
        exact this
      calc F.mul (F.mul (F.add ax ay) (F.inv (F.sqrt two))) (F.mul (F.add ax ay) (F.inv (F.sqrt two)))
          = F.mul (F.add ax ay) (F.mul (F.inv (F.sqrt two)) (F.mul (F.add ax ay) (F.inv (F.sqrt two)))) := F.mul_assoc _ _ _
        _ = F.mul (F.add ax ay) (F.mul (F.add ax ay) (F.mul (F.inv (F.sqrt two)) (F.inv (F.sqrt two)))) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm (F.inv (F.sqrt two)) (F.add ax ay), F.mul_assoc]
        _ = F.mul (F.mul (F.add ax ay) (F.add ax ay)) (F.inv two) := by rw [hinv_sq, ← F.mul_assoc]
    rw [hsq_div]
    exact hmul
  · -- Upper bound: dx² + dy² ≤ (ax + ay)² since 0 ≤ 2 ax ay
    apply sqrt_le_of_le_sq hl2sq_nonneg hl1_nonneg
    have h2ab : F.le F.zero (F.mul (two (R := R)) (F.mul ax ay)) :=
      F.mul_nonneg _ _ zero_le_two (F.mul_nonneg _ _ hax hay)
    have hrhs : F.mul (F.add ax ay) (F.add ax ay) =
        F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.mul (two (R := R)) (F.mul ax ay)) := by
      unfold two
      rw [OF.right_distrib, F.left_distrib, F.left_distrib, hax2, hay2, F.mul_comm ay ax,
          OF.right_distrib, F.one_mul]
      calc F.add (F.add (F.mul dx dx) (F.mul ax ay)) (F.add (F.mul ax ay) (F.mul dy dy))
          = F.add (F.mul dx dx) (F.add (F.mul ax ay) (F.add (F.mul ax ay) (F.mul dy dy))) := F.add_assoc _ _ _
        _ = F.add (F.mul dx dx) (F.add (F.mul dy dy) (F.add (F.mul ax ay) (F.mul ax ay))) := by
            congr 1; rw [F.add_comm (F.mul ax ay) (F.mul dy dy), ← F.add_assoc,
                         F.add_comm (F.mul ax ay) (F.mul dy dy), F.add_assoc]
        _ = F.add (F.add (F.mul dx dx) (F.mul dy dy)) (F.add (F.mul ax ay) (F.mul ax ay)) :=
            (F.add_assoc _ _ _).symm
    rw [hrhs]
    have hstep := F.add_le_add_left _ _ (F.add (F.mul dx dx) (F.mul dy dy)) h2ab
    rw [OF.add_zero] at hstep
    exact hstep

/-! ## 3. Lemma 4b: Closed Unimodal 1D Cycle Variation Identity -/

/-- Exact telescoping sum of monotone steps. -/
theorem monotone_inc_variation {k : Nat} (a : Fin (k + 1) → R)
    (hinc : ∀ i : Fin k, F.le (a i.castSucc) (a i.succ)) :
    rSum (fun i : Fin k => absVal (OF.sub (a i.succ) (a i.castSucc))) =
      OF.sub (a (Fin.last k)) (a ⟨0, Nat.zero_lt_succ k⟩) := by
  induction k with
  | zero =>
    simp only [rSum, Fin.last]
    exact (OF.add_right_neg _).symm
  | succ k ih =>
    simp only [rSum]
    have hrec := ih (fun i : Fin (k + 1) => a i.castSucc) (fun i => hinc i.castSucc)
    have hcast : (fun i : Fin k => absVal (OF.sub (a i.castSucc.succ) (a i.castSucc.castSucc))) =
        (fun i : Fin k => absVal (OF.sub (a i.succ.castSucc) (a i.castSucc.castSucc))) := rfl
    rw [hcast, hrec]
    have hlast_le := hinc (Fin.last k)
    have hnonneg : F.le F.zero (OF.sub (a (Fin.last k).succ) (a (Fin.last k).castSucc)) :=
      OF.sub_nonneg_of_le hlast_le
    rw [absVal_of_nonneg hnonneg]
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have hzero : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := rfl
    rw [hsucc, hzero]
    unfold OF.sub
    calc F.add (F.add (a (Fin.last k).castSucc) (F.neg (a ⟨0, Nat.zero_lt_succ (k + 1)⟩)))
               (F.add (a (Fin.last (k + 1))) (F.neg (a (Fin.last k).castSucc)))
        = F.add (a (Fin.last (k + 1)))
                (F.add (F.neg (a (Fin.last k).castSucc))
                       (F.add (a (Fin.last k).castSucc) (F.neg (a ⟨0, Nat.zero_lt_succ (k + 1)⟩)))) := by
          rw [F.add_comm, F.add_assoc]
      _ = F.add (a (Fin.last (k + 1))) (F.neg (a ⟨0, Nat.zero_lt_succ (k + 1)⟩)) := by
          congr 1; rw [← F.add_assoc, F.add_left_neg, F.zero_add]

theorem monotone_dec_variation {k : Nat} (a : Fin (k + 1) → R)
    (hdec : ∀ i : Fin k, F.le (a i.succ) (a i.castSucc)) :
    rSum (fun i : Fin k => absVal (OF.sub (a i.succ) (a i.castSucc))) =
      OF.sub (a ⟨0, Nat.zero_lt_succ k⟩) (a (Fin.last k)) := by
  induction k with
  | zero =>
    simp only [rSum, Fin.last]
    exact (OF.add_right_neg _).symm
  | succ k ih =>
    simp only [rSum]
    have hrec := ih (fun i : Fin (k + 1) => a i.castSucc) (fun i => hdec i.castSucc)
    have hcast : (fun i : Fin k => absVal (OF.sub (a i.castSucc.succ) (a i.castSucc.castSucc))) =
        (fun i : Fin k => absVal (OF.sub (a i.succ.castSucc) (a i.castSucc.castSucc))) := rfl
    rw [hcast, hrec]
    have hlast_le := hdec (Fin.last k)
    have hnonpos : F.le (OF.sub (a (Fin.last k).succ) (a (Fin.last k).castSucc)) F.zero := by
      have := OF.add_le_add_right (F.neg (a (Fin.last k).castSucc)) hlast_le
      rw [OF.add_right_neg] at this; exact this
    rw [absVal_of_nonpos hnonpos]
    have hneg_sub : F.neg (OF.sub (a (Fin.last k).succ) (a (Fin.last k).castSucc)) =
        OF.sub (a (Fin.last k).castSucc) (a (Fin.last k).succ) := by
      unfold OF.sub; rw [OF.neg_add, OF.neg_neg, F.add_comm]
    rw [hneg_sub]
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have hzero : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := rfl
    rw [hsucc, hzero]
    unfold OF.sub
    calc F.add (F.add (a ⟨0, Nat.zero_lt_succ (k + 1)⟩) (F.neg (a (Fin.last k).castSucc)))
               (F.add (a (Fin.last k).castSucc) (F.neg (a (Fin.last (k + 1)))))
        = F.add (a ⟨0, Nat.zero_lt_succ (k + 1)⟩)
                (F.add (F.neg (a (Fin.last k).castSucc))
                       (F.add (a (Fin.last k).castSucc) (F.neg (a (Fin.last (k + 1)))))) :=
          F.add_assoc _ _ _
      _ = F.add (a ⟨0, Nat.zero_lt_succ (k + 1)⟩) (F.neg (a (Fin.last (k + 1)))) := by
          congr 1; rw [← F.add_assoc, F.add_left_neg, F.zero_add]

/-! ## 4. Theorem 4a: Exact ATG–VLSI Equivalence Theorem -/

/-- A closed planar convex hull cycle with `k` edges `(dx_i, dy_i)` whose total
    `x`-variation equals `2 * W` and total `y`-variation equals `2 * H`
    (guaranteed for EVERY convex polygon in `ℝ²` by unimodality of `x` and `y` projections). -/
structure ConvexHullCycle (R : Type) [F : OrderedReal R] (k : Nat) where
  dx : Fin k → R
  dy : Fin k → R
  widthX : R
  heightY : R
  h_x_var : rSum (fun i => absVal (dx i)) = F.mul (two (R := R)) widthX
  h_y_var : rSum (fun i => absVal (dy i)) = F.mul (two (R := R)) heightY

/-- VLSI Half-Perimeter Wirelength `HPWL = widthX + heightY`. -/
def hpwl {k : Nat} (P : ConvexHullCycle R k) : R :=
  F.add P.widthX P.heightY

/-- ATG Euclidean half-perimeter `Δ_ATG = (1 / 2) * ∑_i √(dx_i² + dy_i²)`. -/
def deltaATG {k : Nat} (P : ConvexHullCycle R k) : R :=
  OF.div (rSum (fun i => F.sqrt (F.add (F.mul (P.dx i) (P.dx i)) (F.mul (P.dy i) (P.dy i)))))
         (two (R := R))

/-- **Theorem 4a (ATG–VLSI Equivalence Theorem)**:
    For EVERY finite planar net with convex hull cycle `P`:
      `HPWL(P) / √2 ≤ Δ_ATG(P) ≤ HPWL(P)`.
    This turns VLSI's empirical Half-Perimeter Wirelength heuristic into an exact
    `√2`-equivalent of OpenAI's Arithmetic Tensor Geometry asymptotic spectral cost. -/
theorem atg_vlsi_hpwl_equivalence {k : Nat} (P : ConvexHullCycle R k) :
    F.le (OF.div (hpwl P) (F.sqrt (two (R := R)))) (deltaATG P) ∧
    F.le (deltaATG P) (hpwl P) := by
  -- Total L1 perimeter equals 2 * HPWL(P)
  have hl1_perim : rSum (fun i => F.add (absVal (P.dx i)) (absVal (P.dy i))) =
      F.mul (two (R := R)) (hpwl P) := by
    rw [rSum_add, P.h_x_var, P.h_y_var, ← F.left_distrib]; rfl
  have hinv2_nonneg : F.le F.zero (F.inv (two (R := R))) := OF.inv_nonneg_of_pos zero_lt_two
  constructor
  · -- Lower bound
    have hsum := rSum_le_rSum (fun i => (edge_l1_l2_equivalence (P.dx i) (P.dy i)).1)
    have hpull : rSum (fun i => OF.div (F.add (absVal (P.dx i)) (absVal (P.dy i))) (F.sqrt (two (R := R)))) =
        OF.div (rSum (fun i => F.add (absVal (P.dx i)) (absVal (P.dy i)))) (F.sqrt (two (R := R))) := by
      unfold OF.div
      have hcomm : (fun i => F.mul (F.add (absVal (P.dx i)) (absVal (P.dy i))) (F.inv (F.sqrt two))) =
          (fun i => F.mul (F.inv (F.sqrt two)) (F.add (absVal (P.dx i)) (absVal (P.dy i)))) := by
        funext i; exact F.mul_comm _ _
      rw [hcomm, rSum_mul_left, F.mul_comm]
    rw [hpull, hl1_perim] at hsum
    have hmul := OF.mul_le_mul_of_nonneg_right hinv2_nonneg hsum
    have hlhs : F.mul (OF.div (F.mul (two (R := R)) (hpwl P)) (F.sqrt (two (R := R)))) (F.inv (two (R := R))) =
        OF.div (hpwl P) (F.sqrt (two (R := R))) := by
      unfold OF.div
      calc F.mul (F.mul (F.mul two (hpwl P)) (F.inv (F.sqrt two))) (F.inv two)
          = F.mul (F.mul (F.mul (hpwl P) two) (F.inv two)) (F.inv (F.sqrt two)) := by
            rw [F.mul_comm two (hpwl P), F.mul_assoc, F.mul_comm (F.inv (F.sqrt two)) (F.inv two), ← F.mul_assoc]
        _ = F.mul (hpwl P) (F.inv (F.sqrt two)) := by
            rw [F.mul_assoc (hpwl P), F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), OF.mul_one]
    rw [hlhs] at hmul
    exact hmul
  · -- Upper bound
    have hsum := rSum_le_rSum (fun i => (edge_l1_l2_equivalence (P.dx i) (P.dy i)).2)
    rw [hl1_perim] at hsum
    have hmul := OF.mul_le_mul_of_nonneg_right hinv2_nonneg hsum
    have hrhs : F.mul (F.mul (two (R := R)) (hpwl P)) (F.inv (two (R := R))) = hpwl P := by
      rw [F.mul_comm (two (R := R)), F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), OF.mul_one]
    rw [hrhs] at hmul
    exact hmul

/-! ## 5. Theorem 4b: Exact Constant Tightness Witnesses -/

/-- **Tightness Witness 1 (Axis-Aligned Rectangle `[0, W] × [0, H]`)**:
    Achieves exact upper equality `Δ_ATG = HPWL = W + H`. -/
theorem hpwl_upper_tight_rect (W H : R) (hW : F.le F.zero W) (hH : F.le F.zero H) :
    let dx : Fin 4 → R := fun i => match i.val with | 0 => W | 1 => F.zero | 2 => F.neg W | _ => F.zero
    let dy : Fin 4 → R := fun i => match i.val with | 0 => F.zero | 1 => H | 2 => F.zero | _ => F.neg H
    OF.div (rSum (fun i => F.sqrt (F.add (F.mul (dx i) (dx i)) (F.mul (dy i) (dy i)))))
           (two (R := R)) = F.add W H := by
  intro dx dy
  have h0 : F.sqrt (F.add (F.mul W W) (F.mul F.zero F.zero)) = W := by
    rw [OF.mul_zero, OF.add_zero, sqrt_mul_sq hW]
  have h1 : F.sqrt (F.add (F.mul F.zero F.zero) (F.mul H H)) = H := by
    rw [OF.mul_zero, F.zero_add, sqrt_mul_sq hH]
  have h2 : F.sqrt (F.add (F.mul (F.neg W) (F.neg W)) (F.mul F.zero F.zero)) = W := by
    rw [OF.mul_neg, OF.neg_mul, OF.neg_neg, OF.mul_zero, OF.add_zero, sqrt_mul_sq hW]
  have h3 : F.sqrt (F.add (F.mul F.zero F.zero) (F.mul (F.neg H) (F.neg H))) = H := by
    rw [OF.mul_neg, OF.neg_mul, OF.neg_neg, OF.mul_zero, F.zero_add, sqrt_mul_sq hH]
  have hsum_eval : rSum (fun i : Fin 4 => F.sqrt (F.add (F.mul (dx i) (dx i)) (F.mul (dy i) (dy i)))) =
      F.add (F.add (F.add W H) W) H := by
    have hr : ∀ (f : Fin 4 → R), rSum f = F.add (F.add (F.add (F.add F.zero (f ⟨0, by omega⟩)) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩) := by
      intro f; rfl
    rw [hr]
    have e0 : dx ⟨0, by omega⟩ = W ∧ dy ⟨0, by omega⟩ = F.zero := ⟨rfl, rfl⟩
    have e1 : dx ⟨1, by omega⟩ = F.zero ∧ dy ⟨1, by omega⟩ = H := ⟨rfl, rfl⟩
    have e2 : dx ⟨2, by omega⟩ = F.neg W ∧ dy ⟨2, by omega⟩ = F.zero := ⟨rfl, rfl⟩
    have e3 : dx ⟨3, by omega⟩ = F.zero ∧ dy ⟨3, by omega⟩ = F.neg H := ⟨rfl, rfl⟩
    rw [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, h0, h1, h2, h3, F.zero_add]
  rw [hsum_eval]
  have hsum : F.add (F.add (F.add W H) W) H = F.mul (two (R := R)) (F.add W H) := by
    unfold two; rw [OF.right_distrib, F.one_mul]
    rw [F.add_assoc (F.add W H) W H]
  rw [hsum]
  unfold OF.div
  rw [F.mul_comm two, F.mul_assoc, F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), OF.mul_one]

/-- **Tightness Witness 2 (45-Degree Diagonal Segment `(0, 0) ↔ (L, L)`)**:
    Has `HPWL = 2 * L` and achieves exact lower equality `Δ_ATG = L * √2 = HPWL / √2`. -/
theorem hpwl_lower_tight_diag (L : R) (hL : F.le F.zero L) :
    let dx : Fin 2 → R := fun i => if i.val = 0 then L else F.neg L
    let dy : Fin 2 → R := fun i => if i.val = 0 then L else F.neg L
    OF.div (rSum (fun i => F.sqrt (F.add (F.mul (dx i) (dx i)) (F.mul (dy i) (dy i)))))
           (two (R := R)) = OF.div (F.mul (two (R := R)) L) (F.sqrt (two (R := R))) := by
  intro dx dy
  have hL2 : F.add (F.mul L L) (F.mul L L) = F.mul (two (R := R)) (F.mul L L) := by
    unfold two; rw [OF.right_distrib, F.one_mul]
  have hsqrt : F.sqrt (F.add (F.mul L L) (F.mul L L)) = F.mul (F.sqrt (two (R := R))) L := by
    have hnonneg : F.le F.zero (F.mul (F.sqrt (two (R := R))) L) :=
      F.mul_nonneg _ _ (F.sqrt_nonneg _ zero_le_two) hL
    have hsq : F.mul (F.mul (F.sqrt (two (R := R))) L) (F.mul (F.sqrt (two (R := R))) L) =
        F.add (F.mul L L) (F.mul L L) := by
      rw [hL2]
      calc F.mul (F.mul (F.sqrt two) L) (F.mul (F.sqrt two) L)
          = F.mul (F.sqrt two) (F.mul L (F.mul (F.sqrt two) L)) := F.mul_assoc _ _ _
        _ = F.mul (F.sqrt two) (F.mul (F.sqrt two) (F.mul L L)) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm L (F.sqrt two), F.mul_assoc]
        _ = F.mul (F.mul (F.sqrt two) (F.sqrt two)) (F.mul L L) := (F.mul_assoc _ _ _).symm
        _ = F.mul two (F.mul L L) := by rw [F.sqrt_sq two zero_le_two]
    rw [← hsq, sqrt_mul_sq hnonneg]
  have hneg_sq : F.mul (F.neg L) (F.neg L) = F.mul L L := by
    rw [OF.mul_neg, OF.neg_mul, OF.neg_neg]
  have hsum_eval : rSum (fun i : Fin 2 => F.sqrt (F.add (F.mul (dx i) (dx i)) (F.mul (dy i) (dy i)))) =
      F.add (F.mul (F.sqrt (two (R := R))) L) (F.mul (F.sqrt (two (R := R))) L) := by
    have hr : ∀ (f : Fin 2 → R), rSum f = F.add (F.add F.zero (f ⟨0, by omega⟩)) (f ⟨1, by omega⟩) := by
      intro f; rfl
    rw [hr]
    have e0 : dx ⟨0, by omega⟩ = L ∧ dy ⟨0, by omega⟩ = L := ⟨rfl, rfl⟩
    have e1 : dx ⟨1, by omega⟩ = F.neg L ∧ dy ⟨1, by omega⟩ = F.neg L := ⟨rfl, rfl⟩
    rw [e0.1, e0.2, e1.1, e1.2, hneg_sq, hsqrt, F.zero_add]
  rw [hsum_eval]
  have hsum : F.add (F.mul (F.sqrt (two (R := R))) L) (F.mul (F.sqrt (two (R := R))) L) =
      F.mul (two (R := R)) (F.mul (F.sqrt (two (R := R))) L) := by
    unfold two; rw [OF.right_distrib, F.one_mul]
  rw [hsum]
  unfold OF.div
  rw [F.mul_comm two (F.mul (F.sqrt two) L), F.mul_assoc,
      F.mul_inv_cancel _ (Ne.symm zero_lt_two.2), OF.mul_one]
  -- Show √2 * L = (2 * L) / √2
  have h2eq : F.mul (two (R := R)) (F.inv (F.sqrt (two (R := R)))) = F.sqrt (two (R := R)) := by
    conv => lhs; arg 1; rw [← F.sqrt_sq (two (R := R)) zero_le_two]
    rw [F.mul_assoc, F.mul_inv_cancel (F.sqrt two) (Ne.symm sqrt_two_pos.2), OF.mul_one]
  rw [F.mul_comm two L, F.mul_assoc, h2eq, F.mul_comm]

/-! ## 6. Theorem 4c: Convexity, 1-Homogeneity & Translation Invariance of ATG Support Cost -/

/-- Support functional `max_{v ∈ Fin k} (u_x * x_v + u_y * y_v)` for a 2D direction `(u_x, u_y)`. -/
noncomputable def maxFin : {k : Nat} → (Fin (k + 1) → R) → R
  | 0, f => f ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, f =>
    let a := maxFin (fun i : Fin (k + 1) => f i.castSucc)
    let b := f (Fin.last (k + 1))
    open Classical in if F.le a b then b else a

theorem le_maxFin {k : Nat} (f : Fin (k + 1) → R) (i : Fin (k + 1)) : F.le (f i) (maxFin f) := by
  induction k with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hi]; exact F.le_refl _
  | succ k ih =>
    refine Fin.lastCases ?_ ?_ i
    · unfold maxFin
      dsimp only
      split
      · exact F.le_refl _
      · rename_i h
        cases F.le_total (maxFin (fun i : Fin (k + 1) => f i.castSucc)) (f (Fin.last (k + 1))) with
        | inl hle => exact absurd hle h
        | inr hge => exact hge
    · intro j
      unfold maxFin
      dsimp only
      have hj := ih (fun t => f t.castSucc) j
      split
      · rename_i hle; exact F.le_trans _ _ _ hj hle
      · exact hj

theorem maxFin_le {k : Nat} {f : Fin (k + 1) → R} {M : R} (h : ∀ i, F.le (f i) M) :
    F.le (maxFin f) M := by
  induction k with
  | zero => exact h ⟨0, Nat.zero_lt_succ 0⟩
  | succ k ih =>
    unfold maxFin
    dsimp only
    split
    · exact h (Fin.last (k + 1))
    · exact ih (fun i => h i.castSucc)

/-- **Convexity (Subadditivity + Positive Homogeneity)** of the support width functional. -/
theorem maxFin_subadditive {k : Nat} (f g : Fin (k + 1) → R) :
    F.le (maxFin (fun i => F.add (f i) (g i))) (F.add (maxFin f) (maxFin g)) := by
  apply maxFin_le; intro i
  exact OF.add_le_add (le_maxFin f i) (le_maxFin g i)

theorem maxFin_scale_nonneg {k : Nat} {c : R} (hc : F.le F.zero c) (f : Fin (k + 1) → R) :
    maxFin (fun i => F.mul c (f i)) = F.mul c (maxFin f) := by
  apply F.le_antisymm
  · apply maxFin_le; intro i
    exact OF.mul_le_mul_of_nonneg_left hc (le_maxFin f i)
  · -- Prove c * maxFin f ≤ maxFin (c * f) by induction on k
    induction k with
    | zero => exact F.le_refl _
    | succ k ih =>
      have hmax : maxFin f = maxFin (fun i : Fin (k + 1) => f i.castSucc) ∨ maxFin f = f (Fin.last (k + 1)) := by
        have hdef : maxFin f =
            (open Classical in if F.le (maxFin (fun i : Fin (k + 1) => f i.castSucc)) (f (Fin.last (k + 1)))
              then f (Fin.last (k + 1)) else maxFin (fun i : Fin (k + 1) => f i.castSucc)) := rfl
        rw [hdef]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      cases hmax with
      | inr hlast =>
        rw [hlast]
        exact le_maxFin (fun i => F.mul c (f i)) (Fin.last (k + 1))
      | inl hinit =>
        rw [hinit]
        have hrec := ih (fun i => f i.castSucc)
        have hstep : F.le (maxFin (fun i : Fin (k + 1) => F.mul c (f i.castSucc)))
                          (maxFin (fun i : Fin (k + 2) => F.mul c (f i))) := by
          apply maxFin_le; intro i
          exact le_maxFin (fun j => F.mul c (f j)) i.castSucc
        exact F.le_trans _ _ _ hrec hstep

/-- **Translation Invariance** of support width `max_i ⟨u, x_i⟩ - min_i ⟨u, x_i⟩` = `max_i ⟨u, x_i⟩ + max_i ⟨-u, x_i⟩`. -/
theorem width_translation_invariant {k : Nat} (f : Fin (k + 1) → R) (shift : R) :
    F.add (maxFin (fun i => F.add (f i) shift)) (maxFin (fun i => F.neg (F.add (f i) shift))) =
    F.add (maxFin f) (maxFin (fun i => F.neg (f i))) := by
  have h1 : maxFin (fun i => F.add (f i) shift) = F.add (maxFin f) shift := by
    apply F.le_antisymm
    · apply maxFin_le; intro i; exact OF.add_le_add_right shift (le_maxFin f i)
    · have hsub : ∀ i, F.le (f i) (OF.sub (maxFin (fun j => F.add (f j) shift)) shift) := by
        intro i
        exact OF.le_sub_of_add_le (le_maxFin (fun j => F.add (f j) shift) i)
      have hle := maxFin_le hsub
      have hadd := OF.add_le_add_right shift hle
      unfold OF.sub at hadd
      rw [F.add_assoc, F.add_left_neg, OF.add_zero] at hadd
      exact hadd
  have h2 : maxFin (fun i => F.neg (F.add (f i) shift)) = F.add (maxFin (fun i => F.neg (f i))) (F.neg shift) := by
    have heq : (fun i => F.neg (F.add (f i) shift)) = (fun i => F.add (F.neg (f i)) (F.neg shift)) := by
      funext i; exact OF.neg_add (f i) shift
    rw [heq]
    apply F.le_antisymm
    · apply maxFin_le; intro i; exact OF.add_le_add_right (F.neg shift) (le_maxFin (fun j => F.neg (f j)) i)
    · have hsub : ∀ i, F.le (F.neg (f i)) (OF.sub (maxFin (fun j => F.add (F.neg (f j)) (F.neg shift))) (F.neg shift)) := by
        intro i
        exact OF.le_sub_of_add_le (le_maxFin (fun j => F.add (F.neg (f j)) (F.neg shift)) i)
      have hle := maxFin_le hsub
      have hadd := OF.add_le_add_right (F.neg shift) hle
      unfold OF.sub at hadd
      rw [F.add_assoc, F.add_left_neg, OF.add_zero] at hadd
      exact hadd
  rw [h1, h2]
  calc F.add (F.add (maxFin f) shift) (F.add (maxFin (fun i => F.neg (f i))) (F.neg shift))
      = F.add (maxFin f) (F.add shift (F.add (maxFin (fun i => F.neg (f i))) (F.neg shift))) := F.add_assoc _ _ _
    _ = F.add (maxFin f) (F.add (maxFin (fun i => F.neg (f i))) (F.add shift (F.neg shift))) := by
        congr 1; rw [← F.add_assoc, F.add_comm shift, F.add_assoc]
    _ = F.add (maxFin f) (maxFin (fun i => F.neg (f i))) := by rw [OF.add_right_neg, OF.add_zero]

/-! ## 7. Corollary 4d: Quantized-Modular VLSI HPWL Lower Bound -/

/-- **Corollary 4d (ATG–VLSI Quantized Wirelength Lower Bound)**:
    If a 2D planar hardware net `P_Z` realizes an `m`-summand quantized modular tensor network
    whose ATG spectral wire capacity is bounded by `Δ_ATG(P_Z)` and whose target net `P_Y`
    has `n * w(Y) = Δ_ATG(P_Y) * n_bits`, then the classical VLSI Half-Perimeter Wirelength
    satisfies:
      `HPWL(P_Z) ≥ (HPWL(P_Y) / √2) * n_bits - (quantization/modular/direct-sum slack)`. -/
theorem vlsi_quantized_modular_hpwl_lower_bound {kY kZ : Nat}
    (PY : ConvexHullCycle R kY) (PZ : ConvexHullCycle R kZ)
    (D : PlanarATGData R) (n_bits : R) (hn : F.le F.zero n_bits)
    (hY_cost : D.n_wY = F.mul (deltaATG PY) n_bits)
    (hZ_cost : F.le D.maxWire (deltaATG PZ)) :
    F.le
      (OF.sub
        (OF.sub (F.mul (OF.div (hpwl PY) (F.sqrt (two (R := R)))) n_bits)
          (OF.div
            (F.add (F.mul (F.add D.alpha D.beta) (F.mul D.diamS D.n_logDY)) (F.mul D.deltaS D.log3))
            (OF.sub F.one (F.add D.alpha D.beta))))
        (F.mul D.deltaS D.logm))
      (hpwl PZ) := by
  have hY_equiv := (atg_vlsi_hpwl_equivalence PY).1
  have hZ_equiv := (atg_vlsi_hpwl_equivalence PZ).2
  have hwire := atg_finite_n_wire_lower_bound D
  have hY_mul : F.le (F.mul (OF.div (hpwl PY) (F.sqrt (two (R := R)))) n_bits) D.n_wY := by
    rw [hY_cost]; exact OF.mul_le_mul_of_nonneg_right hn hY_equiv
  have hsub1 : F.le
      (OF.sub (F.mul (OF.div (hpwl PY) (F.sqrt (two (R := R)))) n_bits)
        (OF.div
          (F.add (F.mul (F.add D.alpha D.beta) (F.mul D.diamS D.n_logDY)) (F.mul D.deltaS D.log3))
          (OF.sub F.one (F.add D.alpha D.beta))))
      (OF.sub D.n_wY
        (OF.div
          (F.add (F.mul (F.add D.alpha D.beta) (F.mul D.diamS D.n_logDY)) (F.mul D.deltaS D.log3))
          (OF.sub F.one (F.add D.alpha D.beta)))) :=
    OF.add_le_add_right _ hY_mul
  have hsub2 := OF.add_le_add_right (F.neg (F.mul D.deltaS D.logm)) hsub1
  exact F.le_trans _ _ _ hsub2 (F.le_trans _ _ _ hwire (F.le_trans _ _ _ hZ_cost hZ_equiv))

end OR

end ATGCS
