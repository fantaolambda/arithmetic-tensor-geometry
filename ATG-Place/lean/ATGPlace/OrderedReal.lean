/-!
# ATGPlace.OrderedReal — Self-Contained Ordered Real Field Interface

Pure Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms)
providing `OrderedReal R` (ordered field with `sqrt`), absolute value, `max`/`min`,
and finite sums `rSum` over `Fin n`.
-/

namespace ATGPlace

class OrderedReal (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  sqrt : R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  zero_ne_one : zero ≠ one
  sqrt_nonneg : ∀ x, le zero x → le zero (sqrt x)
  sqrt_sq : ∀ x, le zero x → mul (sqrt x) (sqrt x) = x

section Algebra

variable {R : Type} [F : OrderedReal R]

def sub (a b : R) : R := F.add a (F.neg b)
def div (a b : R) : R := F.mul a (F.inv b)
def lt (a b : R) : Prop := F.le a b ∧ a ≠ b
def two : R := F.add F.one F.one
def three : R := F.add two F.one
def four : R := F.add two two

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : R) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem neg_neg (a : R) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [add_right_neg, F.add_left_neg]
  have h2 := congrArg (fun x => F.add a x) h
  rw [← F.add_assoc, ← F.add_assoc, add_right_neg, F.zero_add, F.zero_add] at h2
  exact h2

theorem neg_zero : F.neg (F.zero (R := R)) = F.zero := by
  have h := F.add_left_neg (F.zero (R := R))
  rw [add_zero] at h; exact h

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun x => F.add (F.neg (F.mul a F.zero)) x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, add_right_neg, mul_zero]
  have h2 := congrArg (fun x => F.add (F.neg (F.mul a b)) x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero] at h2
  exact h2

theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_add (a b : R) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
    calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
        = F.add a (F.add b (F.add (F.neg a) (F.neg b))) := F.add_assoc _ _ _
      _ = F.add a (F.add (F.neg a) (F.add b (F.neg b))) := by
          congr 1; rw [← F.add_assoc, F.add_comm b (F.neg a), F.add_assoc]
      _ = F.add a (F.add (F.neg a) F.zero) := by rw [add_right_neg]
      _ = F.add a (F.neg a) := by rw [add_zero]
      _ = F.zero := add_right_neg a
  have h2 := congrArg (fun x => F.add (F.neg (F.add a b)) x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero] at h2
  exact h2.symm

theorem add_le_add_right {a b : R} (c : R) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem add_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.add a b) := by
  have h := add_le_add ha hb; rw [F.zero_add] at h; exact h

theorem sub_nonneg_of_le {a b : R} (h : F.le a b) : F.le F.zero (sub b a) := by
  have h1 := add_le_add_right (F.neg a) h; rw [add_right_neg] at h1; exact h1

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (sub b a)) : F.le a b := by
  have h1 := add_le_add_right a h; rw [F.zero_add] at h1
  unfold sub at h1; rw [F.add_assoc, F.add_left_neg, add_zero] at h1; exact h1

theorem sub_le_of_le_add {a b c : R} (h : F.le a (F.add b c)) : F.le (sub a c) b := by
  have h1 := add_le_add_right (F.neg c) h
  rw [F.add_assoc, add_right_neg, add_zero] at h1; exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul c a) (F.mul c b) := by
  have hmul := F.mul_nonneg c (sub b a) hc (sub_nonneg_of_le hab)
  unfold sub at hmul; rw [F.left_distrib, mul_neg] at hmul
  exact le_of_sub_nonneg hmul

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem zero_le_one : F.le F.zero (F.one (R := R)) := by
  cases F.le_total F.zero F.one with
  | inl h => exact h
  | inr h =>
    have hneg : F.le F.zero (F.neg F.one) := by
      have := add_le_add_right (F.neg F.one) h; rw [F.zero_add, add_right_neg] at this; exact this
    have hsq := F.mul_nonneg _ _ hneg hneg
    rw [mul_neg, neg_mul, F.one_mul, neg_neg] at hsq; exact hsq

theorem zero_lt_one : lt F.zero (F.one (R := R)) := ⟨zero_le_one, F.zero_ne_one⟩

theorem zero_le_two : F.le F.zero (two (R := R)) := add_nonneg zero_le_one zero_le_one

theorem zero_lt_two : lt F.zero (two (R := R)) := by
  refine ⟨zero_le_two, ?_⟩
  intro h
  have hstep := add_le_add_right F.one (zero_le_one (R := R))
  rw [F.zero_add] at hstep; unfold two at h; rw [← h] at hstep
  exact F.zero_ne_one (F.le_antisymm _ _ zero_le_one hstep)

theorem zero_le_three : F.le F.zero (three (R := R)) := add_nonneg zero_le_two zero_le_one

theorem zero_lt_three : lt F.zero (three (R := R)) := by
  refine ⟨zero_le_three, ?_⟩
  intro h
  have hstep := add_le_add_right F.one (zero_le_two (R := R))
  rw [F.zero_add] at hstep; unfold three at h; rw [← h] at hstep
  exact F.zero_ne_one (F.le_antisymm _ _ zero_le_one hstep)

theorem zero_le_four : F.le F.zero (four (R := R)) := add_nonneg zero_le_two zero_le_two

theorem inv_nonneg_of_pos {a : R} (hpos : lt F.zero a) : F.le F.zero (F.inv a) := by
  cases F.le_total F.zero (F.inv a) with
  | inl h => exact h
  | inr hle =>
    have hneg : F.le F.zero (F.neg (F.inv a)) := by
      have := add_le_add_right (F.neg (F.inv a)) hle; rw [F.zero_add, add_right_neg] at this; exact this
    have hmul := F.mul_nonneg a (F.neg (F.inv a)) hpos.1 hneg
    rw [mul_neg, F.mul_inv_cancel a (Ne.symm hpos.2)] at hmul
    have h1le0 : F.le F.one F.zero := by
      have := add_le_add_right F.one hmul; rw [F.zero_add, F.add_left_neg] at this; exact this
    exact absurd (F.le_antisymm _ _ zero_le_one h1le0) F.zero_ne_one

theorem sq_nonneg (a : R) : F.le F.zero (F.mul a a) := by
  cases F.le_total F.zero a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hneg : F.le F.zero (F.neg a) := by
      have := add_le_add_right (F.neg a) h; rw [F.zero_add, add_right_neg] at this; exact this
    have hsq := F.mul_nonneg _ _ hneg hneg
    rw [mul_neg, neg_mul, neg_neg] at hsq; exact hsq

theorem le_of_sq_le_sq {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b)
    (hsq : F.le (F.mul a a) (F.mul b b)) : F.le a b := by
  cases F.le_total a b with
  | inl h => exact h
  | inr hba =>
    have hb2_le_a2 : F.le (F.mul b b) (F.mul a a) :=
      F.le_trans _ _ _ (mul_le_mul_of_nonneg_left hb hba) (mul_le_mul_of_nonneg_right ha hba)
    have hsq_eq : F.mul a a = F.mul b b := F.le_antisymm _ _ hsq hb2_le_a2
    have hprod0 : F.mul (sub a b) (F.add a b) = F.zero := by
      unfold sub
      rw [right_distrib, F.left_distrib, F.left_distrib, neg_mul, neg_mul, F.mul_comm b a]
      calc F.add (F.add (F.mul a a) (F.mul a b)) (F.add (F.neg (F.mul a b)) (F.neg (F.mul b b)))
          = F.add (F.mul a a) (F.add (F.mul a b) (F.add (F.neg (F.mul a b)) (F.neg (F.mul b b)))) := F.add_assoc _ _ _
        _ = F.add (F.mul a a) (F.add (F.add (F.mul a b) (F.neg (F.mul a b))) (F.neg (F.mul b b))) := by
            congr 1; rw [F.add_assoc]
        _ = F.add (F.mul a a) (F.neg (F.mul b b)) := by rw [add_right_neg, F.zero_add]
        _ = F.zero := by rw [hsq_eq, add_right_neg]
    by_cases hsub0 : sub a b = F.zero
    · have := congrArg (fun x => F.add x b) hsub0
      unfold sub at this; rw [F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at this
      rw [this]; exact F.le_refl b
    · have hsum0 : F.add a b = F.zero := by
        have := congrArg (fun x => F.mul (F.inv (sub a b)) x) hprod0
        rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hsub0, F.one_mul, mul_zero] at this
        exact this
      have ha0 : a = F.zero := by
        have hle : F.le a F.zero := by
          have := F.add_le_add_left F.zero b a hb; rw [add_zero, hsum0] at this; exact this
        exact F.le_antisymm _ _ hle ha
      have hb0 : b = F.zero := by rw [ha0, F.zero_add] at hsum0; exact hsum0
      rw [ha0, hb0]; exact F.le_refl F.zero

theorem sqrt_le_of_le_sq {x y : R} (hx : F.le F.zero x) (hy : F.le F.zero y)
    (h : F.le x (F.mul y y)) : F.le (F.sqrt x) y := by
  apply le_of_sq_le_sq (F.sqrt_nonneg x hx) hy
  rw [F.sqrt_sq x hx]; exact h

theorem le_sqrt_of_sq_le {x y : R} (hx : F.le F.zero x)
    (h : F.le (F.mul x x) y) : F.le x (F.sqrt y) := by
  have hy : F.le F.zero y := F.le_trans _ _ _ (sq_nonneg x) h
  apply le_of_sq_le_sq hx (F.sqrt_nonneg y hy)
  rw [F.sqrt_sq y hy]; exact h

theorem sqrt_mul_sq {a : R} (ha : F.le F.zero a) : F.sqrt (F.mul a a) = a :=
  F.le_antisymm _ _ (sqrt_le_of_le_sq (sq_nonneg a) ha (F.le_refl _))
                    (le_sqrt_of_sq_le ha (F.le_refl _))

theorem sqrt_pos_of_pos {a : R} (ha : lt F.zero a) : lt F.zero (F.sqrt a) := by
  refine ⟨F.sqrt_nonneg a ha.1, ?_⟩
  intro h
  have hsq := F.sqrt_sq a ha.1
  rw [← h, mul_zero] at hsq
  exact ha.2 hsq

theorem sqrt_two_pos : lt F.zero (F.sqrt (two (R := R))) := sqrt_pos_of_pos zero_lt_two
theorem sqrt_three_pos : lt F.zero (F.sqrt (three (R := R))) := sqrt_pos_of_pos zero_lt_three

theorem one_le_sqrt_two : F.le F.one (F.sqrt (two (R := R))) := by
  apply le_sqrt_of_sq_le zero_le_one
  rw [F.one_mul]
  have h := add_le_add_right F.one (zero_le_one (R := R))
  rw [F.zero_add] at h; exact h

theorem inv_sq_sqrt {a : R} (ha : lt F.zero a) :
    F.mul (F.inv (F.sqrt a)) (F.inv (F.sqrt a)) = F.inv a := by
  have hsp := sqrt_pos_of_pos ha
  have hprod : F.mul a (F.mul (F.inv (F.sqrt a)) (F.inv (F.sqrt a))) = F.one := by
    conv => lhs; arg 1; rw [← F.sqrt_sq a ha.1]
    calc F.mul (F.mul (F.sqrt a) (F.sqrt a)) (F.mul (F.inv (F.sqrt a)) (F.inv (F.sqrt a)))
        = F.mul (F.sqrt a) (F.mul (F.sqrt a) (F.mul (F.inv (F.sqrt a)) (F.inv (F.sqrt a)))) := F.mul_assoc _ _ _
      _ = F.mul (F.sqrt a) (F.mul (F.mul (F.sqrt a) (F.inv (F.sqrt a))) (F.inv (F.sqrt a))) := by
          congr 1; rw [← F.mul_assoc]
      _ = F.mul (F.sqrt a) (F.inv (F.sqrt a)) := by
          congr 1; rw [F.mul_inv_cancel (F.sqrt a) (Ne.symm hsp.2), F.one_mul]
      _ = F.one := F.mul_inv_cancel (F.sqrt a) (Ne.symm hsp.2)
  have h2 := congrArg (fun z => F.mul (F.inv a) z) hprod
  rw [← F.mul_assoc, F.mul_comm (F.inv a), F.mul_inv_cancel a (Ne.symm ha.2), F.one_mul, mul_one] at h2
  exact h2

noncomputable def absVal (a : R) : R :=
  open Classical in if F.le F.zero a then a else F.neg a

theorem absVal_nonneg (a : R) : F.le F.zero (absVal a) := by
  unfold absVal; split
  · assumption
  · rename_i h
    cases F.le_total F.zero a with
    | inl h0 => exact absurd h0 h
    | inr hle =>
      have := add_le_add_right (F.neg a) hle; rw [F.zero_add, add_right_neg] at this; exact this

theorem absVal_sq (a : R) : F.mul (absVal a) (absVal a) = F.mul a a := by
  unfold absVal; split
  · rfl
  · rw [mul_neg, neg_mul, neg_neg]

theorem absVal_of_nonneg {a : R} (h : F.le F.zero a) : absVal a = a := by
  unfold absVal; simp [h]

theorem absVal_of_nonpos {a : R} (h : F.le a F.zero) : absVal a = F.neg a := by
  unfold absVal; split
  · rename_i h0
    have ha0 : a = F.zero := F.le_antisymm _ _ h h0
    rw [ha0, neg_zero]
  · rfl

theorem absVal_neg (a : R) : absVal (F.neg a) = absVal a := by
  cases F.le_total F.zero a with
  | inl h =>
    have hn : F.le (F.neg a) F.zero := by
      have := add_le_add_right (F.neg a) h; rw [F.zero_add, add_right_neg] at this; exact this
    rw [absVal_of_nonneg h, absVal_of_nonpos hn, neg_neg]
  | inr h =>
    have hp : F.le F.zero (F.neg a) := by
      have := add_le_add_right (F.neg a) h; rw [F.zero_add, add_right_neg] at this; exact this
    rw [absVal_of_nonpos h, absVal_of_nonneg hp]

noncomputable def rMax (a b : R) : R := open Classical in if F.le a b then b else a
noncomputable def rMin (a b : R) : R := open Classical in if F.le a b then a else b

theorem rMin_le_rMax (a b : R) : F.le (rMin a b) (rMax a b) := by
  unfold rMin rMax; split
  · assumption
  · rename_i h
    cases F.le_total a b with
    | inl hle => exact absurd hle h
    | inr hge => exact hge

theorem rMin_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (rMin a b) := by
  unfold rMin; split <;> assumption

theorem rMax_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (rMax a b) := by
  unfold rMax; split <;> assumption

theorem rMax_add_rMin (a b : R) : F.add (rMax a b) (rMin a b) = F.add a b := by
  unfold rMax rMin; split
  · exact F.add_comm b a
  · rfl

theorem rMax_sq_add_rMin_sq (a b : R) :
    F.add (F.mul (rMax a b) (rMax a b)) (F.mul (rMin a b) (rMin a b)) =
    F.add (F.mul a a) (F.mul b b) := by
  unfold rMax rMin; split
  · exact F.add_comm _ _
  · rfl

/-- Fundamental octilinear identity: `|dx + dy| + |dx - dy| = 2 * max(|dx|, |dy|)`. -/
theorem abs_add_plus_abs_sub (dx dy : R) :
    F.add (absVal (F.add dx dy)) (absVal (sub dx dy)) =
    F.mul (two (R := R)) (rMax (absVal dx) (absVal dy)) := by
  -- Helper for nonnegative x, y: |x + y| + |x - y| = 2 * max(x, y)
  have hnn : ∀ x y : R, F.le F.zero x → F.le F.zero y →
      F.add (absVal (F.add x y)) (absVal (sub x y)) = F.mul (two (R := R)) (rMax x y) := by
    intro x y hx hy
    have hsum_nn : F.le F.zero (F.add x y) := add_nonneg hx hy
    rw [absVal_of_nonneg hsum_nn]
    unfold rMax two
    rw [right_distrib, F.one_mul]
    split
    · rename_i hxy
      have hnp : F.le (sub x y) F.zero := by
        have := add_le_add_right (F.neg y) hxy; rw [add_right_neg] at this; exact this
      rw [absVal_of_nonpos hnp]
      unfold sub; rw [neg_add, neg_neg, F.add_comm (F.neg x) y]
      calc F.add (F.add x y) (F.add y (F.neg x))
          = F.add y (F.add x (F.add (F.neg x) y)) := by
            rw [F.add_comm x y, F.add_assoc, F.add_comm y (F.neg x)]
        _ = F.add y (F.add (F.add x (F.neg x)) y) := by congr 1; rw [← F.add_assoc]
        _ = F.add y y := by rw [add_right_neg, F.zero_add]
    · rename_i hnot
      have hyx : F.le y x := by
        cases F.le_total x y with
        | inl h => exact absurd h hnot
        | inr h => exact h
      rw [absVal_of_nonneg (sub_nonneg_of_le hyx)]
      unfold sub
      calc F.add (F.add x y) (F.add x (F.neg y))
          = F.add x (F.add y (F.add (F.neg y) x)) := by
            rw [F.add_assoc, F.add_comm x (F.neg y)]
        _ = F.add x (F.add (F.add y (F.neg y)) x) := by congr 1; rw [← F.add_assoc]
        _ = F.add x x := by rw [add_right_neg, F.zero_add]
  -- Reduce general (dx, dy) to nonnegative (|dx|, |dy|) by checking signs of dx, dy
  cases F.le_total F.zero dx with
  | inl hdx =>
    cases F.le_total F.zero dy with
    | inl hdy =>
      rw [absVal_of_nonneg hdx, absVal_of_nonneg hdy]; exact hnn dx dy hdx hdy
    | inr hdy =>
      have hny : F.le F.zero (F.neg dy) := by
        have := add_le_add_right (F.neg dy) hdy; rw [F.zero_add, add_right_neg] at this; exact this
      rw [absVal_of_nonneg hdx, absVal_of_nonpos hdy]
      have h1 : sub dx (F.neg dy) = F.add dx dy := by unfold sub; rw [neg_neg]
      have h2 : F.add dx (F.neg dy) = sub dx dy := rfl
      rw [F.add_comm, ← h1, ← h2]
      exact hnn dx (F.neg dy) hdx hny
  | inr hdx =>
    have hnx : F.le F.zero (F.neg dx) := by
      have := add_le_add_right (F.neg dx) hdx; rw [F.zero_add, add_right_neg] at this; exact this
    cases F.le_total F.zero dy with
    | inl hdy =>
      rw [absVal_of_nonpos hdx, absVal_of_nonneg hdy]
      have h1 : absVal (F.add dx dy) = absVal (sub (F.neg dx) dy) := by
        rw [← absVal_neg (F.add dx dy), neg_add]; rfl
      have h2 : absVal (sub dx dy) = absVal (F.add (F.neg dx) dy) := by
        rw [← absVal_neg (sub dx dy)]; unfold sub; rw [neg_add, neg_neg]
      rw [h1, h2, F.add_comm]
      exact hnn (F.neg dx) dy hnx hdy
    | inr hdy =>
      have hny : F.le F.zero (F.neg dy) := by
        have := add_le_add_right (F.neg dy) hdy; rw [F.zero_add, add_right_neg] at this; exact this
      rw [absVal_of_nonpos hdx, absVal_of_nonpos hdy]
      have h1 : absVal (F.add dx dy) = absVal (F.add (F.neg dx) (F.neg dy)) := by
        rw [← absVal_neg (F.add dx dy), neg_add]
      have h2 : absVal (sub dx dy) = absVal (sub (F.neg dx) (F.neg dy)) := by
        rw [← absVal_neg (sub dx dy)]; unfold sub; rw [neg_add]
      rw [h1, h2]
      exact hnn (F.neg dx) (F.neg dy) hnx hny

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
                (F.add (rSum (fun i => g i.castSucc)) (F.add (f (Fin.last n)) (g (Fin.last n)))) := F.add_assoc _ _ _
      _ = F.add (rSum (fun i => f i.castSucc))
                (F.add (f (Fin.last n)) (F.add (rSum (fun i => g i.castSucc)) (g (Fin.last n)))) := by
          congr 1; rw [← F.add_assoc, F.add_comm (rSum (fun i => g i.castSucc)) (f (Fin.last n)), F.add_assoc]
      _ = F.add (F.add (rSum (fun i => f i.castSucc)) (f (Fin.last n)))
                (F.add (rSum (fun i => g i.castSucc)) (g (Fin.last n))) := (F.add_assoc _ _ _).symm

theorem rSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    rSum (fun i => F.mul c (f i)) = F.mul c (rSum f) := by
  induction n with
  | zero => simp [rSum, mul_zero]
  | succ n ih => simp only [rSum]; rw [ih (fun i => f i.castSucc), F.left_distrib]

theorem rSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    rSum (fun i => F.mul (f i) c) = F.mul (rSum f) c := by
  have h : (fun i => F.mul (f i) c) = (fun i => F.mul c (f i)) := by funext i; exact F.mul_comm _ _
  rw [h, rSum_mul_left, F.mul_comm]

theorem rSum_le_rSum {n : Nat} {f g : Fin n → R} (h : ∀ i, F.le (f i) (g i)) :
    F.le (rSum f) (rSum g) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih => simp only [rSum]; exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem rSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : rSum f = rSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rSum]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

end Algebra
end ATGPlace
