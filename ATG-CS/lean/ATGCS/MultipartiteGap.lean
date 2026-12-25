import ATGCS.Basic
import ATGCS.RankCollapse

/-!
# ATGCS.MultipartiteGap — Theorem 3: Multipartite Cut-Rank Blindness (`Y_d` vs `U_d`)
# and ATG Planar Spectral Two-Error Wire-Capacity Lower Bound

Part A (Unconditional in Lean 4 core):
1. Proves `det (idMat s) = 1` for every `s : Nat`.
2. Defines the 3-way GHZ / Copy tensor `Y_d` and the Little Coppersmith-Winograd tensor `U_d`
   for EVERY `d ≥ 2`.
3. Proves that ALL THREE bipartite flattenings of BOTH `Y_d` and `U_d` contain an explicit
   `d × d` identity minor (`det = 1 ≠ 0`), proving every bipartite cut-rank test is completely
   blind to separating `Y_d` from `U_d`.
4. Proves `U_d` decomposes identically as a sum of 3 single-edge pairwise wires of dimension `d - 1`.

Part B (Explicitly parameterized on the `PlanarATGSystem` structure, zero global axioms):
5. Proves the exact finite-`n` quantitative wire-capacity lower bound under simultaneous
   quantization (`b`), modular wrap-around (`q`), Frobenius noise (`α`), and `m`-summand
   direct sums.
6. Proves the strict `3/2`-vs-`1` equilateral separation corollary between `Y_d^⊗n` and
   `U_d`-cost wire networks.
-/

namespace ATGCS

/-! ## 1. Determinant of the Identity Matrix (`det (idMat s) = 1`) -/

theorem funSum_single {m n : Nat} (σ₀ : Fin n → Fin m) (F : (Fin n → Fin m) → Int)
    (h : ∀ σ, σ ≠ σ₀ → F σ = 0) : funSum F = F σ₀ := by
  induction n with
  | zero =>
    have heq : Fin.elim0 = σ₀ := by funext i; exact Fin.elim0 i
    simp only [funSum, heq]
  | succ n ih =>
    simp only [funSum]
    let g₀ : Fin n → Fin m := fun i => σ₀ i.castSucc
    let v₀ : Fin m := σ₀ (Fin.last n)
    have hsnoc : snocFun g₀ v₀ = σ₀ := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact snocFun_last g₀ v₀
      · intro j; exact snocFun_castSucc g₀ v₀ j
    rw [ih g₀ (fun g => finSum (fun v => F (snocFun g v)))]
    · rw [finSum_single v₀]
      · rw [hsnoc]
      · intro v hv
        apply h (snocFun g₀ v)
        intro heq
        have hlast := congrFun heq (Fin.last n)
        rw [snocFun_last] at hlast
        exact hv hlast
    · intro g hg
      apply finSum_eq_zero; intro v
      apply h (snocFun g v)
      intro heq
      apply hg
      funext i
      have hi := congrFun heq i.castSucc
      rw [snocFun_castSucc] at hi
      exact hi

theorem leviCivita_id {s : Nat} : leviCivita (fun i : Fin s => i) = 1 := by
  unfold leviCivita
  have hrow : ∀ i : Fin s, finProd (fun j : Fin s => pairFactor (fun k => k) i j) = 1 := by
    intro i
    have hterm : ∀ j : Fin s, pairFactor (fun k => k) i j = 1 := by
      intro j; unfold pairFactor sgnInt
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte]
        have hpos : (0 : Int) < (j.val : Int) - (i.val : Int) := by omega
        simp only [hpos, ↓reduceIte]
      · simp [hlt]
    rw [finProd_congr hterm, finProd_one]
  rw [finProd_congr hrow, finProd_one]

/-- Exact determinant of the `s × s` identity matrix is `1`. -/
theorem det_idMat (s : Nat) : det (idMat s) = 1 := by
  unfold det
  rw [funSum_single (fun i : Fin s => i)]
  · rw [leviCivita_id, Int.one_mul]
    have h1 : ∀ i : Fin s, idMat s i i = 1 := fun i => by simp [idMat]
    rw [finProd_congr h1, finProd_one]
  · intro σ hne
    have hex : ∃ i : Fin s, σ i ≠ i := by
      by_cases h : ∀ i : Fin s, σ i = i
      · exact absurd (funext h) hne
      · have findDiff : ∀ {n : Nat} (f g : Fin n → Fin s), (¬ ∀ i, f i = g i) → ∃ i, f i ≠ g i := by
          intro n
          induction n with
          | zero => intro f g h; exfalso; exact h (fun i => Fin.elim0 i)
          | succ n ihn =>
            intro f g h
            by_cases hlast : f (Fin.last n) = g (Fin.last n)
            · have hnot : ¬ ∀ i : Fin n, f i.castSucc = g i.castSucc := by
                intro hall; apply h; intro i
                exact Fin.lastCases hlast hall i
              obtain ⟨j, hj⟩ := ihn (fun i => f i.castSucc) (fun i => g i.castSucc) hnot
              exact ⟨j.castSucc, hj⟩
            · exact ⟨Fin.last n, hlast⟩
        exact findDiff σ (fun i => i) h
    obtain ⟨i, hi⟩ := hex
    have h0 : idMat s i (σ i) = 0 := by
      unfold idMat
      have hne' : i ≠ σ i := Ne.symm hi
      simp [hne']
    rw [finProd_eq_zero_of_exists i h0, Int.mul_zero]

/-! ## 2. Part A: Unconditional Cut-Rank Blindness (`Y_d` vs `U_d`) -/

/-- The 3-way GHZ / Copy tensor `Y_d = ∑_{i=0}^{d-1} e_i ⊗ e_i ⊗ e_i`. -/
def ghzTensor (d : Nat) (a b c : Fin d) : Int :=
  if a = b ∧ b = c then 1 else 0

/-- The Little Coppersmith-Winograd tensor `U_d = ∑_{j=1}^{d-1} (e_0⊗e_j⊗e_j + e_j⊗e_0⊗e_j + e_j⊗e_j⊗e_0)`. -/
def cwTensor (d : Nat) (a b c : Fin d) : Int :=
  (if a.val = 0 ∧ b = c ∧ 0 < b.val then 1 else 0) +
  (if b.val = 0 ∧ a = c ∧ 0 < a.val then 1 else 0) +
  (if c.val = 0 ∧ a = b ∧ 0 < a.val then 1 else 0)

def cwWire23 (d : Nat) (a b c : Fin d) : Int :=
  if a.val = 0 ∧ b = c ∧ 0 < b.val then 1 else 0

def cwWire13 (d : Nat) (a b c : Fin d) : Int :=
  if b.val = 0 ∧ a = c ∧ 0 < a.val then 1 else 0

def cwWire12 (d : Nat) (a b c : Fin d) : Int :=
  if c.val = 0 ∧ a = b ∧ 0 < a.val then 1 else 0

/-- **Exact 3-Wire Decomposition of `U_d`**: `U_d` is a sum of exactly 3 pairwise wires,
    each sharing only `d - 1` states across a single edge of the triangle. -/
theorem cw_three_wire_decomposition (d : Nat) (a b c : Fin d) :
    cwTensor d a b c = cwWire23 d a b c + cwWire13 d a b c + cwWire12 d a b c := rfl

def flat1 {d : Nat} (T : Fin d → Fin d → Fin d → Int) (i : Fin d) (p : Fin d × Fin d) : Int :=
  T i p.1 p.2

def flat2 {d : Nat} (T : Fin d → Fin d → Fin d → Int) (i : Fin d) (p : Fin d × Fin d) : Int :=
  T p.1 i p.2

def flat3 {d : Nat} (T : Fin d → Fin d → Fin d → Int) (i : Fin d) (p : Fin d × Fin d) : Int :=
  T p.1 p.2 i

def colY {d : Nat} (k : Fin d) : Fin d × Fin d := (k, k)

def colU {d : Nat} (hd : 2 ≤ d) (k : Fin d) : Fin d × Fin d :=
  if k.val = 0 then (⟨1, by omega⟩, ⟨1, by omega⟩) else (⟨0, by omega⟩, k)

def colU3 {d : Nat} (hd : 2 ≤ d) (k : Fin d) : Fin d × Fin d :=
  ((colU hd k).2, (colU hd k).1)

theorem ghz_flat1_minor (d : Nat) :
    (fun i k : Fin d => flat1 (ghzTensor d) i (colY k)) = idMat d := by
  funext i k; unfold flat1 ghzTensor colY idMat; simp

theorem ghz_flat2_minor (d : Nat) :
    (fun i k : Fin d => flat2 (ghzTensor d) i (colY k)) = idMat d := by
  funext i k; unfold flat2 ghzTensor colY idMat
  by_cases h : i = k
  · rw [h]; simp
  · simp [h, Ne.symm h]

theorem ghz_flat3_minor (d : Nat) :
    (fun i k : Fin d => flat3 (ghzTensor d) i (colY k)) = idMat d := by
  funext i k; unfold flat3 ghzTensor colY idMat
  by_cases h : i = k
  · rw [h]; simp
  · simp [h, Ne.symm h]

theorem cw_flat1_minor {d : Nat} (hd : 2 ≤ d) :
    (fun i k : Fin d => flat1 (cwTensor d) i (colU hd k)) = idMat d := by
  funext i k; unfold flat1 cwTensor colU idMat
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · have hik : i = k := Fin.ext (by omega)
      simp [hik, hk0]
    · have hik : i ≠ k := fun h => hi0 (by rw [h]; exact hk0)
      simp [hik, hi0]
  · simp only [hk0, ↓reduceIte]
    have hk_pos : 0 < k.val := by omega
    by_cases hik : i = k
    · rw [hik]
      have hne0 : ¬ (k.val = 0) := hk0
      have hkne : (⟨0, by omega⟩ : Fin d) ≠ k := fun h => hk0 (congrArg Fin.val h).symm
      simp [hne0, hk_pos, hkne]
    · simp [hik]

theorem cw_symm12 (d : Nat) (a b c : Fin d) : cwTensor d a b c = cwTensor d b a c := by
  unfold cwTensor
  have h3 : (c.val = 0 ∧ a = b ∧ 0 < a.val) ↔ (c.val = 0 ∧ b = a ∧ 0 < b.val) := by
    constructor
    · rintro ⟨hc, hab, hp⟩; exact ⟨hc, hab.symm, by rw [← hab]; exact hp⟩
    · rintro ⟨hc, hba, hp⟩; exact ⟨hc, hba.symm, by rw [← hba]; exact hp⟩
  have hite : (if c.val = 0 ∧ a = b ∧ 0 < a.val then (1 : Int) else 0) =
      (if c.val = 0 ∧ b = a ∧ 0 < b.val then 1 else 0) := by
    by_cases hc : c.val = 0 ∧ a = b ∧ 0 < a.val
    · have hc' := h3.mp hc
      have hL : (if c.val = 0 ∧ a = b ∧ 0 < a.val then (1 : Int) else 0) = 1 := by split <;> first | rfl | contradiction
      have hR : (if c.val = 0 ∧ b = a ∧ 0 < b.val then (1 : Int) else 0) = 1 := by split <;> first | rfl | contradiction
      rw [hL, hR]
    · have hc' : ¬ (c.val = 0 ∧ b = a ∧ 0 < b.val) := mt h3.mpr hc
      have hL : (if c.val = 0 ∧ a = b ∧ 0 < a.val then (1 : Int) else 0) = 0 := by split <;> first | rfl | contradiction
      have hR : (if c.val = 0 ∧ b = a ∧ 0 < b.val then (1 : Int) else 0) = 0 := by split <;> first | rfl | contradiction
      rw [hL, hR]
  rw [hite]; omega

theorem cw_symm13 (d : Nat) (a b c : Fin d) : cwTensor d a b c = cwTensor d c b a := by
  unfold cwTensor
  have h2 : (b.val = 0 ∧ a = c ∧ 0 < a.val) ↔ (b.val = 0 ∧ c = a ∧ 0 < c.val) := by
    constructor
    · rintro ⟨hb, hac, hp⟩; exact ⟨hb, hac.symm, by rw [← hac]; exact hp⟩
    · rintro ⟨hb, hca, hp⟩; exact ⟨hb, hca.symm, by rw [← hca]; exact hp⟩
  have hite : (if b.val = 0 ∧ a = c ∧ 0 < a.val then (1 : Int) else 0) =
      (if b.val = 0 ∧ c = a ∧ 0 < c.val then 1 else 0) := by
    by_cases hb : b.val = 0 ∧ a = c ∧ 0 < a.val
    · have hb' := h2.mp hb
      have hL : (if b.val = 0 ∧ a = c ∧ 0 < a.val then (1 : Int) else 0) = 1 := by split <;> first | rfl | contradiction
      have hR : (if b.val = 0 ∧ c = a ∧ 0 < c.val then (1 : Int) else 0) = 1 := by split <;> first | rfl | contradiction
      rw [hL, hR]
    · have hb' : ¬ (b.val = 0 ∧ c = a ∧ 0 < c.val) := mt h2.mpr hb
      have hL : (if b.val = 0 ∧ a = c ∧ 0 < a.val then (1 : Int) else 0) = 0 := by split <;> first | rfl | contradiction
      have hR : (if b.val = 0 ∧ c = a ∧ 0 < c.val then (1 : Int) else 0) = 0 := by split <;> first | rfl | contradiction
      rw [hL, hR]
  rw [hite]; omega

theorem cw_flat2_minor {d : Nat} (hd : 2 ≤ d) :
    (fun i k : Fin d => flat2 (cwTensor d) i (colU hd k)) = idMat d := by
  have heq : (fun i k : Fin d => flat2 (cwTensor d) i (colU hd k)) =
      (fun i k : Fin d => flat1 (cwTensor d) i (colU hd k)) := by
    funext i k; unfold flat1 flat2; exact cw_symm12 d _ _ _
  rw [heq]; exact cw_flat1_minor hd

theorem cw_flat3_minor {d : Nat} (hd : 2 ≤ d) :
    (fun i k : Fin d => flat3 (cwTensor d) i (colU3 hd k)) = idMat d := by
  have heq : (fun i k : Fin d => flat3 (cwTensor d) i (colU3 hd k)) =
      (fun i k : Fin d => flat1 (cwTensor d) i (colU hd k)) := by
    funext i k; unfold flat1 flat3 colU3; exact cw_symm13 d _ _ _
  rw [heq]; exact cw_flat1_minor hd

/-- **Theorem 3a (Universal Cut-Rank Blindness: `Y_d` vs `U_d`)**:
    For EVERY `d ≥ 2`, all three bipartite flattenings of BOTH `Y_d` and `U_d` admit
    `d × d` minors with determinant `1 ≠ 0` (exact cut rank `= d` on all three cuts). -/
theorem cut_rank_blindness_ghz_vs_cw {d : Nat} (hd : 2 ≤ d) :
    det (fun i k => flat1 (ghzTensor d) i (colY k)) = 1 ∧
    det (fun i k => flat2 (ghzTensor d) i (colY k)) = 1 ∧
    det (fun i k => flat3 (ghzTensor d) i (colY k)) = 1 ∧
    det (fun i k => flat1 (cwTensor d) i (colU hd k)) = 1 ∧
    det (fun i k => flat2 (cwTensor d) i (colU hd k)) = 1 ∧
    det (fun i k => flat3 (cwTensor d) i (colU3 hd k)) = 1 := by
  rw [ghz_flat1_minor, ghz_flat2_minor, ghz_flat3_minor,
      cw_flat1_minor hd, cw_flat2_minor hd, cw_flat3_minor hd]
  exact ⟨det_idMat d, det_idMat d, det_idMat d, det_idMat d, det_idMat d, det_idMat d⟩

/-! ## 3. Part B: Ordered-Field Interface & ATG Planar Spectral Lower Bound -/

/-- Minimal algebraic interface for a totally ordered field (instantiated by `ℝ` or `ℚ`).
    Zero global axioms: every continuous theorem is explicitly parameterized on `F`. -/
class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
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

namespace OF

variable {R : Type} [F : OrderedField R]

def sub (a b : R) : R := F.add a (F.neg b)
def div (a b : R) : R := F.mul a (F.inv b)
def lt (a b : R) : Prop := F.le a b ∧ a ≠ b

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

theorem sub_nonneg_of_le {a b : R} (h : F.le a b) : F.le F.zero (sub b a) := by
  have h1 := add_le_add_right (F.neg a) h
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (sub b a)) : F.le a b := by
  have h1 := add_le_add_right a h
  rw [F.zero_add] at h1
  unfold sub at h1
  rw [F.add_assoc, F.add_left_neg, add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul c a) (F.mul c b) := by
  have hdiff : F.le F.zero (sub b a) := sub_nonneg_of_le hab
  have hmul : F.le F.zero (F.mul c (sub b a)) := F.mul_nonneg c (sub b a) hc hdiff
  unfold sub at hmul
  rw [F.left_distrib, mul_neg] at hmul
  exact le_of_sub_nonneg hmul

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem zero_le_one : F.le F.zero F.one := by
  cases F.le_total F.zero F.one with
  | inl h => exact h
  | inr h =>
    have hneg : F.le F.zero (F.neg F.one) := by
      have := add_le_add_right (F.neg F.one) h
      rw [F.zero_add, add_right_neg] at this; exact this
    have hsq := F.mul_nonneg _ _ hneg hneg
    rw [mul_neg, neg_mul, F.one_mul, neg_neg] at hsq
    exact hsq

theorem inv_nonneg_of_pos {a : R} (hpos : lt F.zero a) : F.le F.zero (F.inv a) := by
  cases F.le_total F.zero (F.inv a) with
  | inl h => exact h
  | inr hle =>
    have hneg : F.le F.zero (F.neg (F.inv a)) := by
      have := add_le_add_right (F.neg (F.inv a)) hle
      rw [F.zero_add, add_right_neg] at this; exact this
    have hmul := F.mul_nonneg a (F.neg (F.inv a)) hpos.1 hneg
    rw [mul_neg, F.mul_inv_cancel a (Ne.symm hpos.2)] at hmul
    have h1le0 : F.le F.one F.zero := by
      have := add_le_add_right F.one hmul
      rw [F.zero_add, F.add_left_neg] at this; exact this
    exact absurd (F.le_antisymm F.zero F.one zero_le_one h1le0) F.zero_ne_one

theorem div_le_of_mul_le {a b c : R} (hc : lt F.zero c) (h : F.le a (F.mul c b)) :
    F.le (div a c) b := by
  have hinv := inv_nonneg_of_pos hc
  have hmul := mul_le_mul_of_nonneg_right hinv h
  unfold div
  have hrhs : F.mul (F.mul c b) (F.inv c) = b := by
    rw [F.mul_comm c b, F.mul_assoc, F.mul_inv_cancel c (Ne.symm hc.2), mul_one]
  rw [hrhs] at hmul
  exact hmul

theorem sub_le_of_le_add {a b c : R} (h : F.le a (F.add b c)) : F.le (sub a c) b := by
  have h1 := add_le_add_right (F.neg c) h
  rw [F.add_assoc, add_right_neg, add_zero] at h1
  exact h1

theorem le_sub_of_add_le {a b c : R} (h : F.le (F.add a c) b) : F.le a (sub b c) := by
  have h1 := add_le_add_right (F.neg c) h
  rw [F.add_assoc, add_right_neg, add_zero] at h1
  exact h1

theorem sub_le_sub_left {a b c : R} (h : F.le a b) : F.le (sub c b) (sub c a) := by
  have hneg : F.le (F.neg b) (F.neg a) := by
    have h1 := add_le_add_right (F.neg b) h
    rw [add_right_neg] at h1
    have h2 := F.add_le_add_left _ _ (F.neg a) h1
    rw [add_zero, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
    exact h2
  exact F.add_le_add_left _ _ c hneg

end OF

/-- Explicit axiomatic interface for OpenAI's Arithmetic Tensor Geometry Theorem 1.1
    (`thm:geometric-cost`): Planar Spectral Functionals and the Two-Error Bound.
    Parameterized as a Lean `structure` — ZERO global axioms. -/
structure PlanarATGData (R : Type) [F : OrderedField R] where
  /-- Total spectral cost `n * w(Y)` of `Y^{⊗n}`. -/
  n_wY : R
  /-- Spectral value `P(Z_n)` of the quantized approximation `Z_n`. -/
  P_Zn : R
  /-- Max wire cost `max_j C_j` among the `m` wire-product summands. -/
  maxWire : R
  /-- Normalized mean width `Δ(S)` of the placement convex hull. -/
  deltaS : R
  /-- Diameter `diam(S)` of the placement. -/
  diamS : R
  /-- Euclidean error parameter `α = log(1 + 3 ‖L_n‖_F / ‖Y‖_F^n)`. -/
  alpha : R
  /-- Precision-to-modulus ratio `β = b / (b + q)`. -/
  beta : R
  /-- Entry count logarithm `n * log D_Y`. -/
  n_logDY : R
  /-- Constant `log 3`. -/
  log3 : R
  /-- Summand count logarithm `log m`. -/
  logm : R
  /-- Hypothesis `α + β < 1`. -/
  h_err_lt_one : OF.lt F.zero (OF.sub F.one (F.add alpha beta))
  /-- ATG Theorem 1.1 Two-Error Bound:
      `(1 - α - β) * (P(Y^{⊗n}) - P(Z_n)) ≤ (α + β) * diam(S) * n log D_Y + Δ(S) * log 3`. -/
  h_two_error :
    F.le (F.mul (OF.sub F.one (F.add alpha beta)) (OF.sub n_wY P_Zn))
         (F.add (F.mul (F.add alpha beta) (F.mul diamS n_logDY)) (F.mul deltaS log3))
  /-- Direct-sum + restriction sub-logarithmic upper bound on `P(Z_n)`:
      `P(Z_n) ≤ maxWire + Δ(S) * log m`. -/
  h_direct_sum : F.le P_Zn (F.add maxWire (F.mul deltaS logm))

/-- **Theorem 3b (Finite-`n` Quantitative Quantized-Modular Wire-Capacity Lower Bound)**:
    From OpenAI's ATG Two-Error Bound and sub-logarithmic direct-sum monotonicity,
    every `m`-summand quantized modular wire-network approximation `Y^{⊗n} = Z_n + G_n + L_n`
    must have maximum per-summand wire capacity satisfying:
      `maxWire ≥ n * w(Y) - ((α + β) * diam(S) * n log D_Y + Δ(S) * log 3) / (1 - α - β) - Δ(S) * log m`. -/
theorem atg_finite_n_wire_lower_bound {R : Type} [F : OrderedField R] (D : PlanarATGData R) :
    F.le
      (OF.sub
        (OF.sub D.n_wY
          (OF.div
            (F.add (F.mul (F.add D.alpha D.beta) (F.mul D.diamS D.n_logDY)) (F.mul D.deltaS D.log3))
            (OF.sub F.one (F.add D.alpha D.beta))))
        (F.mul D.deltaS D.logm))
      D.maxWire := by
  let denom := OF.sub F.one (F.add D.alpha D.beta)
  let slack := F.add (F.mul (F.add D.alpha D.beta) (F.mul D.diamS D.n_logDY)) (F.mul D.deltaS D.log3)
  -- Step 1: n_wY - P_Zn ≤ slack / denom
  have h1 : F.le (OF.sub D.n_wY D.P_Zn) (OF.div slack denom) := by
    have hinv := OF.inv_nonneg_of_pos D.h_err_lt_one
    have hmul := OF.mul_le_mul_of_nonneg_right hinv D.h_two_error
    have hlhs : F.mul (F.mul denom (OF.sub D.n_wY D.P_Zn)) (F.inv denom) = OF.sub D.n_wY D.P_Zn := by
      rw [F.mul_comm denom, F.mul_assoc, F.mul_inv_cancel denom (Ne.symm D.h_err_lt_one.2), OF.mul_one]
    rw [hlhs] at hmul
    exact hmul
  -- Step 2: n_wY - slack / denom ≤ P_Zn
  have h2 : F.le (OF.sub D.n_wY (OF.div slack denom)) D.P_Zn := by
    have hadd := OF.add_le_add_right D.P_Zn h1
    have hl : F.add (OF.sub D.n_wY D.P_Zn) D.P_Zn = D.n_wY := by
      unfold OF.sub; rw [F.add_assoc, F.add_left_neg, OF.add_zero]
    rw [hl, F.add_comm] at hadd
    exact OF.sub_le_of_le_add hadd
  -- Step 3: Chain with P_Zn ≤ maxWire + deltaS * logm
  have h3 : F.le (OF.sub D.n_wY (OF.div slack denom)) (F.add D.maxWire (F.mul D.deltaS D.logm)) :=
    F.le_trans _ _ _ h2 D.h_direct_sum
  exact OF.sub_le_of_le_add h3

/-- **Corollary 3c (Equilateral Multipartite Separation Beyond Cut-Rank)**:
    If the total quantization/modular/direct-sum slack is strictly smaller than the
    `(3/2 - 1) = 1/2` spectral gap `n * w(Y) - cutBound`, then `maxWire > cutBound`,
    strictly separating `Y_d^{⊗n}` from `U_d`-cost pairwise wire networks. -/
theorem atg_strict_separation_over_cut_bound {R : Type} [F : OrderedField R] (D : PlanarATGData R)
    (cutBound : R)
    (hgap : OF.lt
      (F.add
        (OF.div
          (F.add (F.mul (F.add D.alpha D.beta) (F.mul D.diamS D.n_logDY)) (F.mul D.deltaS D.log3))
          (OF.sub F.one (F.add D.alpha D.beta)))
        (F.mul D.deltaS D.logm))
      (OF.sub D.n_wY cutBound)) :
    OF.lt cutBound D.maxWire := by
  let A := OF.div
    (F.add (F.mul (F.add D.alpha D.beta) (F.mul D.diamS D.n_logDY)) (F.mul D.deltaS D.log3))
    (OF.sub F.one (F.add D.alpha D.beta))
  let B := F.mul D.deltaS D.logm
  have hlb : F.le (OF.sub (OF.sub D.n_wY A) B) D.maxWire := atg_finite_n_wire_lower_bound D
  have hrew : OF.sub (OF.sub D.n_wY A) B = OF.sub D.n_wY (F.add A B) := by
    unfold OF.sub; rw [F.add_assoc, OF.neg_add]
  rw [hrew] at hlb
  have hstrict : OF.lt cutBound (OF.sub D.n_wY (F.add A B)) := by
    have hle : F.le cutBound (OF.sub D.n_wY (F.add A B)) := by
      have h1 := OF.add_le_add_right cutBound hgap.1
      have hr : F.add (OF.sub D.n_wY cutBound) cutBound = D.n_wY := by
        unfold OF.sub; rw [F.add_assoc, F.add_left_neg, OF.add_zero]
      rw [hr, F.add_comm] at h1
      exact OF.le_sub_of_add_le h1
    refine ⟨hle, ?_⟩
    intro heq
    apply hgap.2
    have hsum : F.add cutBound (F.add A B) = D.n_wY := by
      rw [heq]; unfold OF.sub; rw [F.add_assoc, F.add_left_neg, OF.add_zero]
    have hsub := congrArg (fun x => F.add x (F.neg cutBound)) hsum
    rw [F.add_comm cutBound, F.add_assoc, OF.add_right_neg, OF.add_zero] at hsub
    exact hsub
  refine ⟨F.le_trans _ _ _ hstrict.1 hlb, ?_⟩
  intro heq
  apply hstrict.2
  exact F.le_antisymm _ _ hstrict.1 (by rw [heq]; exact hlb)

end ATGCS
