/-!
# ATGCS.Basic — Core Algebra, Finite Sums, Levi-Civita Determinant & Pigeonhole

Self-contained Lean 4 core formalization (zero external dependencies, zero `sorry`,
zero custom axioms) of:
1. Finite sums (`finSum`), products (`finProd`), and counts (`finCount`) over `Fin n`.
2. Function-space sums (`funSum`) and Boolean-mask sums (`maskSum`), plus swap invariance.
3. Vandermonde-product Levi-Civita symbol `leviCivita` and Leibniz determinant `det`.
4. Multilinearity, alternating property, and row-sum expansion of `det`.
5. Pigeonhole Principle and Rank-Row Vanishing Theorem over `Int`.
-/

namespace ATGCS

/-! ## 0. Tiny `Fin` Helpers -/

theorem castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

theorem last_ne_castSucc {n : Nat} (i : Fin n) : Fin.last n ≠ i.castSucc :=
  Ne.symm (castSucc_ne_last i)

/-! ## 1. Finite Sums, Products, and Counts over `Fin n` -/

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def finProd : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)

def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => finCount (fun i : Fin n => p i.castSucc) + (if p (Fin.last n) then 1 else 0)

def update {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (v : α) : Fin n → α :=
  fun k => if k = i then v else f k

theorem update_same {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (v : α) :
    update f i v i = v := by
  simp [update]

theorem update_ne {n : Nat} {α : Type} (f : Fin n → α) {i k : Fin n} (h : k ≠ i) (v : α) :
    update f i v k = f k := by
  simp [update, h]

theorem update_self {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) :
    update f i (f i) = f := by
  funext k; simp only [update]; split <;> simp_all

theorem update_idem {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (v w : α) :
    update (update f i v) i w = update f i w := by
  funext k; simp only [update]; split <;> rfl

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finProd_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finProd]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finCount_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    finCount p = finCount q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finCount]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_congr h, finSum_zero]

theorem finSum_dvd {n : Nat} {d : Int} {f : Fin n → Int} (h : ∀ i, d ∣ f i) :
    d ∣ finSum f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ n ih =>
    simp only [finSum]
    exact Int.dvd_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_const {n : Nat} (c : Int) :
    finSum (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_eq_zero (fun _ => rfl)
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_single {n : Nat} (i₀ : Fin n) (f : Fin n → Int)
    (h : ∀ i, i ≠ i₀ → f i = 0) : finSum f = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    revert h
    refine Fin.lastCases ?_ ?_ i₀
    · intro h
      simp only [finSum]
      have h0 : finSum (fun i : Fin n => f i.castSucc) = 0 :=
        finSum_eq_zero (fun i => h i.castSucc (castSucc_ne_last i))
      rw [h0, Int.zero_add]
    · intro j h
      simp only [finSum]
      have hlast : f (Fin.last n) = 0 := h (Fin.last n) (last_ne_castSucc j)
      have hrec : finSum (fun i : Fin n => f i.castSucc) = f j.castSucc :=
        ih j (fun i => f i.castSucc) (fun i hi => h i.castSucc (fun heq => hi (Fin.castSucc_inj.mp heq)))
      rw [hrec, hlast, Int.add_zero]

theorem finProd_mul {n : Nat} (f g : Fin n → Int) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Int.mul_assoc, Int.mul_left_comm (finProd (fun i => g i.castSucc)), ← Int.mul_assoc]

theorem finProd_const {n : Nat} (c : Int) :
    finProd (fun _ : Fin n => c) = c ^ n := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd]
    rw [ih, Int.pow_succ]

theorem finProd_one {n : Nat} : finProd (fun _ : Fin n => (1 : Int)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finProd, ih]

theorem finProd_eq_zero_of_exists {n : Nat} {f : Fin n → Int} (i : Fin n) (hi : f i = 0) :
    finProd f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · intro hi
      simp only [finProd]
      rw [hi, Int.mul_zero]
    · intro j hi
      simp only [finProd]
      rw [ih j hi, Int.zero_mul]

theorem finProd_extract {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finProd f = f a * finProd (update f a 1) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ a
    · simp only [finProd]
      have hcast : (fun i : Fin n => update f (Fin.last n) 1 i.castSucc) = (fun i => f i.castSucc) := by
        funext i; simp [update, castSucc_ne_last]
      rw [hcast]
      simp only [update, ↓reduceIte, Int.mul_comm]
      rw [Int.one_mul]
    · intro j
      simp only [finProd]
      have hlast : update f j.castSucc 1 (Fin.last n) = f (Fin.last n) := by
        simp [update, last_ne_castSucc]
      have hcast : (fun i : Fin n => update f j.castSucc 1 i.castSucc) =
          update (fun i : Fin n => f i.castSucc) j 1 := by
        funext i; simp only [update]
        by_cases hi : i = j
        · subst hi; simp
        · have : i.castSucc ≠ j.castSucc := fun h => hi (Fin.castSucc_inj.mp h)
          simp [hi, this]
      rw [hlast, hcast, ih j (fun i => f i.castSucc), Int.mul_assoc]

theorem finProd_extract2 {n : Nat} {a b : Fin n} (hab : a ≠ b) (f : Fin n → Int) :
    finProd f = f a * f b * finProd (update (update f a 1) b 1) := by
  rw [finProd_extract a f, finProd_extract b (update f a 1)]
  rw [update_ne f (Ne.symm hab) 1, Int.mul_assoc]

theorem finProd_update_add {n : Nat} (f : Fin n → Int) (i : Fin n) (a b : Int) :
    finProd (update f i (a + b)) = finProd (update f i a) + finProd (update f i b) := by
  rw [finProd_extract i (update f i (a + b)), finProd_extract i (update f i a),
      finProd_extract i (update f i b)]
  simp only [update_same, update_idem, Int.add_mul]

theorem finProd_update_mul {n : Nat} (f : Fin n → Int) (i : Fin n) (c a : Int) :
    finProd (update f i (c * a)) = c * finProd (update f i a) := by
  rw [finProd_extract i (update f i (c * a)), finProd_extract i (update f i a)]
  simp only [update_same, update_idem, Int.mul_assoc]

/-- Swapping two indices in `Fin n`. -/
def swapIdx {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem swapIdx_self {n : Nat} (a i : Fin n) : swapIdx a a i = i := by
  simp only [swapIdx]
  by_cases h : i = a
  · rw [h]; simp
  · simp [h]

theorem swapIdx_involutive {n : Nat} (a b i : Fin n) :
    swapIdx a b (swapIdx a b i) = i := by
  simp only [swapIdx]
  by_cases h1 : i = a
  · rw [h1]; by_cases h12 : a = b
    · rw [h12]; simp
    · have hba : b ≠ a := Ne.symm h12
      simp [hba]
  · by_cases h2 : i = b
    · rw [h2]; simp
    · simp [h1, h2]

theorem swapIdx_comm {n : Nat} (a b i : Fin n) : swapIdx a b i = swapIdx b a i := by
  simp only [swapIdx]
  by_cases h1 : i = a
  · rw [h1]; by_cases h2 : a = b <;> simp [h2]
  · by_cases h2 : i = b
    · rw [h2]; simp
    · simp [h1, h2]

theorem swapIdx_conj {n : Nat} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (i : Fin n) :
    swapIdx a c i = swapIdx a b (swapIdx b c (swapIdx a b i)) := by
  have hba : b ≠ a := Ne.symm hab
  have hcb : c ≠ b := Ne.symm hbc
  have hca : c ≠ a := Ne.symm hac
  simp only [swapIdx]
  by_cases hia : i = a
  · rw [hia]; simp [hcb, hca]
  · by_cases hib : i = b
    · rw [hib]; simp [hab, hba, hac, hbc]
    · by_cases hic : i = c
      · rw [hic]; simp [hca, hcb, hba]
      · simp [hia, hib, hic]

theorem finProd_swapIdx {n : Nat} (a b : Fin n) (f : Fin n → Int) :
    finProd (fun i => f (swapIdx a b i)) = finProd f := by
  by_cases hab : a = b
  · rw [hab]; exact finProd_congr (fun i => by rw [swapIdx_self])
  · rw [finProd_extract2 hab (fun i => f (swapIdx a b i)), finProd_extract2 hab f]
    have ha : swapIdx a b a = b := by simp [swapIdx]
    have hb : swapIdx a b b = a := by simp [swapIdx, Ne.symm hab]
    rw [ha, hb, Int.mul_comm (f b) (f a)]
    congr 1
    apply finProd_congr; intro i
    simp only [update]
    by_cases hib : i = b
    · simp [hib]
    · by_cases hia : i = a
      · simp [hia]
      · simp [hib, hia, swapIdx]

/-! ## 2. Function-Space & Boolean-Mask Summation -/

def snocFun {n : Nat} {α : Type} (g : Fin n → α) (v : α) : Fin (n + 1) → α :=
  Fin.lastCases v g

theorem snocFun_castSucc {n : Nat} {α : Type} (g : Fin n → α) (v : α) (i : Fin n) :
    snocFun g v i.castSucc = g i := by
  simp [snocFun]

theorem snocFun_last {n : Nat} {α : Type} (g : Fin n → α) (v : α) :
    snocFun g v (Fin.last n) = v := by
  simp [snocFun]

def funSum {m : Nat} : {n : Nat} → ((Fin n → Fin m) → Int) → Int
  | 0, F => F Fin.elim0
  | n + 1, F => funSum (fun g : Fin n → Fin m => finSum (fun v : Fin m => F (snocFun g v)))

theorem funSum_congr {m n : Nat} {F G : (Fin n → Fin m) → Int} (h : ∀ σ, F σ = G σ) :
    funSum F = funSum G := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    simp only [funSum]
    apply ih; intro g; apply finSum_congr; intro v; exact h (snocFun g v)

theorem funSum_zero {m n : Nat} : funSum (fun _ : Fin n → Fin m => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [funSum]
    rw [funSum_congr (fun _ => finSum_zero)]
    exact ih

theorem funSum_add {m n : Nat} (F G : (Fin n → Fin m) → Int) :
    funSum (fun σ => F σ + G σ) = funSum F + funSum G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [funSum]
    rw [funSum_congr (fun g => finSum_add (fun v => F (snocFun g v)) (fun v => G (snocFun g v)))]
    exact ih _ _

theorem funSum_neg {m n : Nat} (F : (Fin n → Fin m) → Int) :
    funSum (fun σ => -F σ) = -funSum F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [funSum]
    rw [funSum_congr (fun g => finSum_neg (fun v => F (snocFun g v)))]
    exact ih _

theorem funSum_mul_left {m n : Nat} (c : Int) (F : (Fin n → Fin m) → Int) :
    funSum (fun σ => c * F σ) = c * funSum F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [funSum]
    rw [funSum_congr (fun g => finSum_mul_left c (fun v => F (snocFun g v)))]
    exact ih _

theorem funSum_eq_zero {m n : Nat} {F : (Fin n → Fin m) → Int} (h : ∀ σ, F σ = 0) :
    funSum F = 0 := by
  rw [funSum_congr h, funSum_zero]

theorem funSum_dvd {m n : Nat} {d : Int} {F : (Fin n → Fin m) → Int} (h : ∀ σ, d ∣ F σ) :
    d ∣ funSum F := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    simp only [funSum]
    exact ih (fun g => finSum_dvd (fun v => h (snocFun g v)))

theorem funSum_finSum {m n k : Nat} (F : Fin k → (Fin n → Fin m) → Int) :
    funSum (fun σ => finSum (fun t : Fin k => F t σ)) = finSum (fun t : Fin k => funSum (F t)) := by
  induction k with
  | zero => simp only [finSum]; exact funSum_zero
  | succ k ih =>
    simp only [finSum]
    rw [funSum_add, ih (fun t => F t.castSucc)]

def swapCoord {m n : Nat} (a b : Fin n) (σ : Fin n → Fin m) : Fin n → Fin m :=
  fun i => σ (swapIdx a b i)

theorem swapCoord_self {m n : Nat} (a : Fin n) (σ : Fin n → Fin m) :
    swapCoord a a σ = σ := by
  funext i; exact congrArg σ (swapIdx_self a i)

theorem swapCoord_comm {m n : Nat} (a b : Fin n) (σ : Fin n → Fin m) :
    swapCoord a b σ = swapCoord b a σ := by
  funext i; exact congrArg σ (swapIdx_comm a b i)

theorem swapCoord_conj {m n : Nat} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (σ : Fin n → Fin m) :
    swapCoord a c σ = swapCoord a b (swapCoord b c (swapCoord a b σ)) := by
  funext i; exact congrArg σ (swapIdx_conj hab hbc hac i)

theorem funSum_swapCoord_last2 {m n : Nat} (F : (Fin (n + 2) → Fin m) → Int) :
    funSum (fun σ => F (swapCoord (Fin.last n).castSucc (Fin.last (n + 1)) σ)) = funSum F := by
  simp only [funSum]
  apply funSum_congr; intro g
  have hcomm := finSum_comm (fun u v => F (snocFun (snocFun g v) u))
  rw [← hcomm]
  apply finSum_congr; intro u
  apply finSum_congr; intro v
  congr 1
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hne : Fin.last (n + 1) ≠ (Fin.last n).castSucc := last_ne_castSucc (Fin.last n)
    simp [swapCoord, swapIdx, hne, snocFun]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [swapCoord, swapIdx, snocFun]
    · intro k
      have ha : k.castSucc.castSucc ≠ (Fin.last n).castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hb : k.castSucc.castSucc ≠ Fin.last (n + 1) := last_ne_castSucc k.castSucc |>.symm
      simp [swapCoord, swapIdx, ha, hb, snocFun]

theorem funSum_swapCoord {m n : Nat} (a b : Fin n) (F : (Fin n → Fin m) → Int) :
    funSum (fun σ => F (swapCoord a b σ)) = funSum F := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    have hcast : ∀ (u v : Fin n) (G : (Fin (n + 1) → Fin m) → Int),
        funSum (fun σ => G (swapCoord u.castSucc v.castSucc σ)) = funSum G := by
      intro u v G
      simp only [funSum]
      have hpull : ∀ (g : Fin n → Fin m),
          finSum (fun w : Fin m => G (swapCoord u.castSucc v.castSucc (snocFun g w))) =
          finSum (fun w : Fin m => G (snocFun (swapCoord u v g) w)) := by
        intro g; apply finSum_congr; intro w; congr 1; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [swapCoord, swapIdx, last_ne_castSucc u, last_ne_castSucc v, snocFun]
        · intro k
          simp only [swapCoord, snocFun_castSucc]
          have hs : swapIdx u.castSucc v.castSucc k.castSucc = (swapIdx u v k).castSucc := by
            simp only [swapIdx]
            by_cases hku : k = u
            · rw [hku]; simp
            · have hku' : k.castSucc ≠ u.castSucc := fun h => hku (Fin.castSucc_inj.mp h)
              by_cases hkv : k = v
              · simp only [hku, hku', ↓reduceIte]; rw [hkv]; simp
              · have hkv' : k.castSucc ≠ v.castSucc := fun h => hkv (Fin.castSucc_inj.mp h)
                simp [hku, hku', hkv, hkv']
          rw [hs, snocFun_castSucc]
      rw [funSum_congr hpull]
      exact ih u v (fun g => finSum (fun w => G (snocFun g w)))
    have hlastRight : ∀ (a' : Fin n) (G : (Fin (n + 1) → Fin m) → Int),
        funSum (fun σ => G (swapCoord a'.castSucc (Fin.last n) σ)) = funSum G := by
      intro a' G
      cases n with
      | zero => exact Fin.elim0 a'
      | succ k =>
        by_cases hal : a' = Fin.last k
        · rw [hal]; exact funSum_swapCoord_last2 G
        · have h1 : a'.castSucc ≠ (Fin.last k).castSucc := fun h => hal (Fin.castSucc_inj.mp h)
          have h2 : (Fin.last k).castSucc ≠ Fin.last (k + 1) := castSucc_ne_last (Fin.last k)
          have h3 : a'.castSucc ≠ Fin.last (k + 1) := castSucc_ne_last a'
          rw [funSum_congr (fun σ => by rw [swapCoord_conj h1 h2 h3])]
          rw [hcast a' (Fin.last k) (fun τ => G (swapCoord a'.castSucc (Fin.last k).castSucc (swapCoord (Fin.last k).castSucc (Fin.last (k + 1)) τ)))]
          rw [funSum_swapCoord_last2 (fun τ => G (swapCoord a'.castSucc (Fin.last k).castSucc τ))]
          rw [hcast a' (Fin.last k) G]
    refine Fin.lastCases ?_ ?_ a
    · refine Fin.lastCases ?_ ?_ b
      · exact funSum_congr (fun σ => by rw [swapCoord_self])
      · intro b'
        rw [funSum_congr (fun σ => by rw [swapCoord_comm])]
        exact hlastRight b' F
    · intro a'
      refine Fin.lastCases ?_ ?_ b
      · exact hlastRight a' F
      · intro b'; exact hcast a' b' F

/-- Summation over Boolean masks `Fin n → Bool`. -/
def maskSum : {n : Nat} → ((Fin n → Bool) → Int) → Int
  | 0, F => F Fin.elim0
  | n + 1, F => maskSum (fun K : Fin n → Bool => F (snocFun K false) + F (snocFun K true))

theorem maskSum_dvd {n : Nat} {d : Int} {F : (Fin n → Bool) → Int} (h : ∀ K, d ∣ F K) :
    d ∣ maskSum F := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    simp only [maskSum]
    exact ih (fun K => Int.dvd_add (h (snocFun K false)) (h (snocFun K true)))

/-! ## 3. Levi-Civita Sign Symbol & Leibniz Determinant over `Int` -/

def sgnInt (z : Int) : Int :=
  if 0 < z then 1 else if z < 0 then -1 else 0

theorem sgnInt_neg (z : Int) : sgnInt (-z) = -sgnInt z := by
  simp only [sgnInt]
  split <;> split <;> omega

def pairFactor {s : Nat} (σ : Fin s → Fin s) (i j : Fin s) : Int :=
  if i.val < j.val then sgnInt ((σ j : Int) - (σ i : Int)) else 1

def leviCivita {s : Nat} (σ : Fin s → Fin s) : Int :=
  finProd (fun i : Fin s => finProd (fun j : Fin s => pairFactor σ i j))

theorem leviCivita_swap_adj {s : Nat} (k : Fin s) (hk : k.val + 1 < s) (σ : Fin s → Fin s) :
    leviCivita (swapCoord k ⟨k.val + 1, hk⟩ σ) = -leviCivita σ := by
  let k' : Fin s := ⟨k.val + 1, hk⟩
  have hkk' : k ≠ k' := by intro h; have := congrArg Fin.val h; simp [k'] at this
  have hkk'_lt : k.val < k'.val := by simp [k']
  let rowProd := fun (τ : Fin s → Fin s) (i : Fin s) => finProd (fun j : Fin s => pairFactor τ i j)
  change finProd (rowProd (swapCoord k k' σ)) = -finProd (rowProd σ)
  rw [finProd_extract2 hkk' (rowProd (swapCoord k k' σ)), finProd_extract2 hkk' (rowProd σ)]
  have hrest : finProd (update (update (rowProd (swapCoord k k' σ)) k 1) k' 1) =
      finProd (update (update (rowProd σ) k 1) k' 1) := by
    apply finProd_congr; intro i
    simp only [update]
    by_cases hik' : i = k'
    · simp [hik']
    · by_cases hik : i = k
      · simp [hik]
      · simp only [hik', hik, ↓reduceIte, rowProd]
        rw [← finProd_swapIdx k k' (fun j => pairFactor (swapCoord k k' σ) i j)]
        apply finProd_congr; intro j
        simp only [pairFactor, swapCoord]
        have hi_sw : swapIdx k k' i = i := by simp [swapIdx, hik, hik']
        rw [hi_sw, swapIdx_involutive]
        have hlt_iff : (i.val < (swapIdx k k' j).val) ↔ (i.val < j.val) := by
          have hi_ne1 : i.val ≠ k.val := fun h => hik (Fin.ext h)
          have hi_ne2 : i.val ≠ k.val + 1 := fun h => hik' (Fin.ext h)
          simp only [swapIdx]
          by_cases hjk : j = k
          · rw [hjk]; simp [k']; omega
          · by_cases hjk' : j = k'
            · rw [hjk']; simp [Ne.symm hkk', k']; omega
            · simp [hjk, hjk']
        by_cases h : i.val < j.val
        · have h' : i.val < (swapIdx k k' j).val := hlt_iff.mpr h
          simp [h, h']
        · have h' : ¬ (i.val < (swapIdx k k' j).val) := mt hlt_iff.mp h
          simp [h, h']
  have hpair : rowProd (swapCoord k k' σ) k * rowProd (swapCoord k k' σ) k' =
      -(rowProd σ k * rowProd σ k') := by
    simp only [rowProd]
    rw [← finProd_mul, ← finProd_mul]
    rw [finProd_extract2 hkk' (fun j => pairFactor (swapCoord k k' σ) k j * pairFactor (swapCoord k k' σ) k' j)]
    rw [finProd_extract2 hkk' (fun j => pairFactor σ k j * pairFactor σ k' j)]
    have hrest2 : finProd (update (update (fun j => pairFactor (swapCoord k k' σ) k j * pairFactor (swapCoord k k' σ) k' j) k 1) k' 1) =
        finProd (update (update (fun j => pairFactor σ k j * pairFactor σ k' j) k 1) k' 1) := by
      apply finProd_congr; intro j
      simp only [update]
      by_cases hjk' : j = k'
      · simp [hjk']
      · by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk', hjk, ↓reduceIte, pairFactor, swapCoord]
          have h1 : swapIdx k k' k = k' := by simp [swapIdx]
          have h2 : swapIdx k k' k' = k := by simp [swapIdx, Ne.symm hkk']
          have h3 : swapIdx k k' j = j := by simp [swapIdx, hjk, hjk']
          rw [h1, h2, h3]
          have hj_ne1 : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          have hj_ne2 : j.val ≠ k.val + 1 := fun h => hjk' (Fin.ext h)
          by_cases hkj : k.val < j.val
          · have hk'j : k'.val < j.val := by simp [k']; omega
            simp [hkj, hk'j, Int.mul_comm]
          · have hk'j : ¬ (k'.val < j.val) := by simp [k']; omega
            simp [hkj, hk'j]
    rw [hrest2]
    have hsw_kk : pairFactor (swapCoord k k' σ) k k = 1 := by simp [pairFactor]
    have hsw_k'k : pairFactor (swapCoord k k' σ) k' k = 1 := by
      simp only [pairFactor]; have : ¬ (k'.val < k.val) := by omega
      simp [this]
    have hsw_k'k' : pairFactor (swapCoord k k' σ) k' k' = 1 := by simp [pairFactor]
    have hsw_kk' : pairFactor (swapCoord k k' σ) k k' = -sgnInt ((σ k' : Int) - (σ k : Int)) := by
      simp only [pairFactor, hkk'_lt, ↓reduceIte, swapCoord]
      have h1 : swapIdx k k' k' = k := by simp [swapIdx, Ne.symm hkk']
      have h2 : swapIdx k k' k = k' := by simp [swapIdx]
      rw [h1, h2]
      have hneg : (σ k : Int) - (σ k' : Int) = -((σ k' : Int) - (σ k : Int)) := by omega
      rw [hneg, sgnInt_neg]
    have h_kk : pairFactor σ k k = 1 := by simp [pairFactor]
    have h_k'k : pairFactor σ k' k = 1 := by
      simp only [pairFactor]; have : ¬ (k'.val < k.val) := by omega
      simp [this]
    have h_k'k' : pairFactor σ k' k' = 1 := by simp [pairFactor]
    have h_kk' : pairFactor σ k k' = sgnInt ((σ k' : Int) - (σ k : Int)) := by
      simp [pairFactor, hkk'_lt]
    rw [hsw_kk, hsw_k'k, hsw_k'k', hsw_kk', h_kk, h_k'k, h_k'k', h_kk']
    simp [Int.neg_mul]
  rw [hrest, hpair, Int.neg_mul]

theorem leviCivita_swap_lt {s : Nat} : ∀ (d : Nat) (a b : Fin s),
    b.val = a.val + d + 1 → ∀ (σ : Fin s → Fin s),
    leviCivita (swapCoord a b σ) = -leviCivita σ
  | 0, a, b, h, σ => by
    have hk : a.val + 1 < s := by omega
    have hb : b = ⟨a.val + 1, hk⟩ := Fin.ext (by omega)
    subst hb
    exact leviCivita_swap_adj a hk σ
  | d + 1, a, b, h, σ => by
    have hm_lt : a.val + d + 1 < s := by omega
    let m : Fin s := ⟨a.val + d + 1, hm_lt⟩
    have hab : a ≠ b := by intro heq; have := congrArg Fin.val heq; omega
    have ham : a ≠ m := by intro heq; have := congrArg Fin.val heq; simp [m] at this; omega
    have hmb : m ≠ b := by intro heq; have := congrArg Fin.val heq; simp [m] at this; omega
    rw [swapCoord_conj ham hmb hab σ]
    rw [leviCivita_swap_lt d a m (by simp [m])]
    have hmb_eq : b.val = m.val + 0 + 1 := by simp [m]; omega
    rw [leviCivita_swap_lt 0 m b hmb_eq]
    rw [leviCivita_swap_lt d a m (by simp [m])]
    omega

theorem leviCivita_swapCoord {s : Nat} {a b : Fin s} (hab : a ≠ b) (σ : Fin s → Fin s) :
    leviCivita (swapCoord a b σ) = -leviCivita σ := by
  by_cases hlt : a.val < b.val
  · exact leviCivita_swap_lt (b.val - a.val - 1) a b (by omega) σ
  · have hgt : b.val < a.val := by
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
    rw [swapCoord_comm]
    exact leviCivita_swap_lt (a.val - b.val - 1) b a (by omega) σ

/-- Leibniz determinant of an `s × s` integer matrix. -/
def det {s : Nat} (A : Fin s → Fin s → Int) : Int :=
  funSum (fun σ : Fin s → Fin s => leviCivita σ * finProd (fun i => A i (σ i)))

theorem det_congr {s : Nat} {A B : Fin s → Fin s → Int} (h : ∀ i j, A i j = B i j) :
    det A = det B := by
  unfold det
  apply funSum_congr; intro σ
  congr 1; apply finProd_congr; intro i; exact h i (σ i)

theorem det_update_add {s : Nat} (A : Fin s → Fin s → Int) (i : Fin s) (u v : Fin s → Int) :
    det (update A i (fun j => u j + v j)) = det (update A i u) + det (update A i v) := by
  unfold det
  rw [← funSum_add]
  apply funSum_congr; intro σ
  have hrow : ∀ w : Fin s → Int,
      (fun k : Fin s => update A i w k (σ k)) = update (fun k => A k (σ k)) i (w (σ i)) := by
    intro w; funext k; simp only [update]; split <;> simp_all
  rw [hrow (fun j => u j + v j), hrow u, hrow v]
  rw [finProd_update_add, Int.mul_add]

theorem det_update_smul {s : Nat} (A : Fin s → Fin s → Int) (i : Fin s) (c : Int) (u : Fin s → Int) :
    det (update A i (fun j => c * u j)) = c * det (update A i u) := by
  unfold det
  rw [← funSum_mul_left]
  apply funSum_congr; intro σ
  have hrow : ∀ w : Fin s → Int,
      (fun k : Fin s => update A i w k (σ k)) = update (fun k => A k (σ k)) i (w (σ i)) := by
    intro w; funext k; simp only [update]; split <;> simp_all
  rw [hrow (fun j => c * u j), hrow u]
  rw [finProd_update_mul, Int.mul_left_comm]

theorem det_update_zero {s : Nat} (A : Fin s → Fin s → Int) (i : Fin s) :
    det (update A i (fun _ => 0)) = 0 := by
  have h := det_update_smul A i 0 (fun _ => 0)
  have h0 : (fun _ : Fin s => (0 : Int) * (0 : Int)) = (fun _ => (0 : Int)) := by funext j; simp
  rw [h0, Int.zero_mul] at h
  exact h

theorem det_update_finSum {s R : Nat} (A : Fin s → Fin s → Int) (i : Fin s) (f : Fin R → Fin s → Int) :
    det (update A i (fun j => finSum (fun t : Fin R => f t j))) =
    finSum (fun t : Fin R => det (update A i (f t))) := by
  induction R with
  | zero =>
    simp only [finSum]
    exact det_update_zero A i
  | succ R ih =>
    simp only [finSum]
    rw [det_update_add A i (fun j => finSum (fun t : Fin R => f t.castSucc j)) (f (Fin.last R))]
    rw [ih (fun t => f t.castSucc)]

theorem det_eq_zero_of_eq_rows {s : Nat} (A : Fin s → Fin s → Int) {a b : Fin s}
    (hab : a ≠ b) (heq : ∀ j, A a j = A b j) : det A = 0 := by
  have hneg : det A = -det A := by
    unfold det
    conv => lhs; rw [← funSum_swapCoord a b (fun σ => leviCivita σ * finProd (fun i => A i (σ i)))]
    rw [← funSum_neg]
    apply funSum_congr; intro σ
    rw [leviCivita_swapCoord hab σ, Int.neg_mul]
    have hprod : finProd (fun i => A i (swapCoord a b σ i)) = finProd (fun i => A i (σ i)) := by
      rw [← finProd_swapIdx a b (fun i => A i (swapCoord a b σ i))]
      apply finProd_congr; intro i
      simp only [swapCoord, swapIdx_involutive]
      simp only [swapIdx]
      by_cases hia : i = a
      · rw [hia]; simp [heq (σ a)]
      · by_cases hib : i = b
        · rw [hib]; simp [Ne.symm hab, (heq (σ b)).symm]
        · simp [hia, hib]
    rw [hprod]
  omega

/-- Row-wise mixing of two matrices according to a Boolean mask `K`. -/
def mixRows {s : Nat} (K : Fin s → Bool) (Z G : Fin s → Fin s → Int) : Fin s → Fin s → Int :=
  fun i => if K i then Z i else G i

theorem det_add_rows_aux {s : Nat} (Z G : Fin s → Fin s → Int) :
    ∀ (k : Nat) (_hk : k ≤ s) (tail : Fin s → Bool),
    det (fun i j => if i.val < k then Z i j + G i j else mixRows tail Z G i j) =
    maskSum (fun K : Fin k → Bool =>
      det (fun i =>
        if hi : i.val < k then
          if K ⟨i.val, hi⟩ then Z i else G i
        else mixRows tail Z G i))
  | 0, _, tail => by
    simp only [maskSum]
    apply det_congr; intro i j
    have h0 : ¬ (i.val < 0) := by omega
    simp [h0]
  | k + 1, hk, tail => by
    let idx : Fin s := ⟨k, hk⟩
    let base : Fin s → Fin s → Int :=
      fun i j => if i.val < k then Z i j + G i j else mixRows tail Z G i j
    have hsplit : (fun i j => if i.val < k + 1 then Z i j + G i j else mixRows tail Z G i j) =
        update base idx (fun j => Z idx j + G idx j) := by
      funext i j
      simp only [update, base]
      by_cases hi : i = idx
      · rw [hi]; simp [idx]
      · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
        by_cases hlt : i.val < k
        · simp [hi, hlt, hiff.mpr hlt]
        · simp [hi, hlt, mt hiff.mp hlt]
    rw [hsplit, det_update_add]
    have hZ : update base idx (Z idx) =
        (fun i j => if i.val < k then Z i j + G i j else mixRows (update tail idx true) Z G i j) := by
      funext i j
      by_cases hi : i = idx
      · rw [hi]; simp [update, idx, mixRows]
      · simp only [update_ne _ hi, base, mixRows]
    have hG : update base idx (G idx) =
        (fun i j => if i.val < k then Z i j + G i j else mixRows (update tail idx false) Z G i j) := by
      funext i j
      by_cases hi : i = idx
      · rw [hi]; simp [update, idx, mixRows]
      · simp only [update_ne _ hi, base, mixRows]
    rw [hZ, hG]
    rw [det_add_rows_aux Z G k (by omega) (update tail idx true)]
    rw [det_add_rows_aux Z G k (by omega) (update tail idx false)]
    simp only [maskSum]
    have hadd : ∀ (n : Nat) (F1 F2 : (Fin n → Bool) → Int),
        maskSum F1 + maskSum F2 = maskSum (fun K => F1 K + F2 K) := by
      intro n
      induction n with
      | zero => intro F1 F2; rfl
      | succ n ihn =>
        intro F1 F2; simp only [maskSum]
        rw [ihn]
        congr 1; funext K; omega
    rw [Int.add_comm, hadd]
    congr 1; funext K
    congr 1
    · apply det_congr; intro i j
      by_cases h1 : i.val < k
      · have h2 : i.val < k + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hcast : (⟨i.val, h2⟩ : Fin (k + 1)) = (⟨i.val, h1⟩ : Fin k).castSucc := rfl
        rw [hcast, snocFun_castSucc]
      · by_cases h2 : i.val < k + 1
        · have heq : i.val = k := by omega
          have hi : i = idx := Fin.ext heq
          have hlast : (⟨i.val, h2⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
          simp only [h1, h2, ↓reduceDIte]
          rw [hlast, snocFun_last]
          simp [mixRows, update, hi]
        · have hi : i ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
          simp [h1, h2, mixRows, update, hi]
    · apply det_congr; intro i j
      by_cases h1 : i.val < k
      · have h2 : i.val < k + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hcast : (⟨i.val, h2⟩ : Fin (k + 1)) = (⟨i.val, h1⟩ : Fin k).castSucc := rfl
        rw [hcast, snocFun_castSucc]
      · by_cases h2 : i.val < k + 1
        · have heq : i.val = k := by omega
          have hi : i = idx := Fin.ext heq
          have hlast : (⟨i.val, h2⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
          simp only [h1, h2, ↓reduceDIte]
          rw [hlast, snocFun_last]
          simp [mixRows, update, hi]
        · have hi : i ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
          simp [h1, h2, mixRows, update, hi]

/-- Full multilinear row-sum expansion of `det (Z + G)`. -/
theorem det_add_rows {s : Nat} (Z G : Fin s → Fin s → Int) :
    det (fun i j => Z i j + G i j) = maskSum (fun K : Fin s → Bool => det (mixRows K Z G)) := by
  have h := det_add_rows_aux Z G s (Nat.le_refl s) (fun _ => false)
  have hL : (fun i j => if i.val < s then Z i j + G i j else mixRows (fun _ => false) Z G i j) =
      (fun i j => Z i j + G i j) := by
    funext i j; simp [i.isLt]
  rw [hL] at h
  rw [h]
  congr 1; funext K
  apply det_congr; intro i j
  simp [i.isLt, mixRows]

/-! ## 4. Pigeonhole Principle & Rank-Row Vanishing Theorem -/

theorem exists_true_of_finCount_pos {n : Nat} (p : Fin n → Bool) (h : 0 < finCount p) :
    ∃ a : Fin n, p a = true := by
  induction n with
  | zero => simp [finCount] at h
  | succ n ih =>
    simp only [finCount] at h
    cases hlast : p (Fin.last n) with
    | true => exact ⟨Fin.last n, hlast⟩
    | false =>
      rw [hlast] at h
      simp at h
      obtain ⟨a, ha⟩ := ih (fun i => p i.castSucc) h
      exact ⟨a.castSucc, ha⟩

theorem exists_two_true_of_finCount_ge2 {n : Nat} (p : Fin n → Bool) (h : 2 ≤ finCount p) :
    ∃ a b : Fin n, a ≠ b ∧ p a = true ∧ p b = true := by
  induction n with
  | zero => simp [finCount] at h
  | succ n ih =>
    simp only [finCount] at h
    cases hlast : p (Fin.last n) with
    | false =>
      rw [hlast] at h
      simp at h
      obtain ⟨a, b, hab, ha, hb⟩ := ih (fun i => p i.castSucc) h
      exact ⟨a.castSucc, b.castSucc, fun heq => hab (Fin.castSucc_inj.mp heq), ha, hb⟩
    | true =>
      rw [hlast] at h
      simp at h
      obtain ⟨a, ha⟩ := exists_true_of_finCount_pos (fun i : Fin n => p i.castSucc) (by omega)
      exact ⟨a.castSucc, Fin.last n, castSucc_ne_last a, ha, hlast⟩

theorem bool_split_count (a b : Bool) :
    (if a = true then 1 else 0) = (if (a && b) = true then 1 else 0) + (if (a && !b) = true then 1 else 0) := by
  cases a <;> cases b <;> rfl

theorem finCount_split {n : Nat} (p q : Fin n → Bool) :
    finCount p = finCount (fun i => p i && q i) + finCount (fun i => p i && !q i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finCount]
    have hrec := ih (fun i => p i.castSucc) (fun i => q i.castSucc)
    have hlast := bool_split_count (p (Fin.last n)) (q (Fin.last n))
    omega

/-- Exact Pigeonhole Principle on Boolean-filtered domains. -/
theorem pigeonhole_mask : ∀ {s R : Nat} (K : Fin s → Bool) (t : Fin s → Fin R),
    R < finCount K → ∃ a b : Fin s, a ≠ b ∧ K a = true ∧ K b = true ∧ t a = t b
  | _, 0, K, t, hgt => by
    obtain ⟨a, _⟩ := exists_true_of_finCount_pos K hgt
    exact Fin.elim0 (t a)
  | s, R + 1, K, t, hgt => by
    let hitLast : Fin s → Bool := fun i => K i && decide (t i = Fin.last R)
    let restMask : Fin s → Bool := fun i => K i && !decide (t i = Fin.last R)
    have hsum := finCount_split K (fun i => decide (t i = Fin.last R))
    by_cases h2 : 2 ≤ finCount hitLast
    · obtain ⟨a, b, hab, ha, hb⟩ := exists_two_true_of_finCount_ge2 hitLast h2
      have ha' : K a = true ∧ t a = Fin.last R := by
        simp only [hitLast, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha
      have hb' : K b = true ∧ t b = Fin.last R := by
        simp only [hitLast, Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb
      exact ⟨a, b, hab, ha'.1, hb'.1, by rw [ha'.2, hb'.2]⟩
    · have hrest_gt : R < finCount restMask := by
        change finCount K = finCount hitLast + finCount restMask at hsum
        omega
      let t' : Fin s → Fin R := fun i =>
        if hlt : (t i).val < R then ⟨(t i).val, hlt⟩ else ⟨0, by
          cases R with
          | zero =>
            exfalso
            have hall : ∀ j : Fin s, restMask j = false := by
              intro j; simp only [restMask]
              have : t j = Fin.last 0 := Fin.ext (by omega)
              simp [this]
            have hzero : ∀ {n : Nat}, finCount (fun _ : Fin n => false) = 0 := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn => simp [finCount, ihn]
            rw [finCount_congr hall, hzero] at hrest_gt
            omega
          | succ _ => omega⟩
      obtain ⟨a, b, hab, ha, hb, ht'⟩ := pigeonhole_mask restMask t' hrest_gt
      have ha' : K a = true ∧ t a ≠ Fin.last R := by
        simp only [restMask, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ha
        exact ha
      have hb' : K b = true ∧ t b ≠ Fin.last R := by
        simp only [restMask, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hb
        exact hb
      have hta_lt : (t a).val < R := by
        have := (t a).isLt
        have hne : (t a).val ≠ R := fun h => ha'.2 (Fin.ext h)
        omega
      have htb_lt : (t b).val < R := by
        have := (t b).isLt
        have hne : (t b).val ≠ R := fun h => hb'.2 (Fin.ext h)
        omega
      have ht_eq : t a = t b := by
        have hval := congrArg Fin.val ht'
        simp only [t', hta_lt, htb_lt, ↓reduceDIte] at hval
        exact Fin.ext hval
      exact ⟨a, b, hab, ha'.1, hb'.1, ht_eq⟩

/-- **Rank-Row Vanishing Theorem**:
    If `Z = P * Q` has factorization rank `≤ R` (over `Int`) and `K : Fin s → Bool` selects
    strictly more than `R` rows from `Z`, then `det (mixRows K Z G) = 0`. -/
theorem det_eq_zero_of_rank_rows_gt_aux {s R : Nat}
    (P : Fin s → Fin R → Int) (Q : Fin R → Fin s → Int)
    (K : Fin s → Bool) (hgt : R < finCount K) :
    ∀ (k : Nat) (_hk : k ≤ s) (G : Fin s → Fin s → Int) (t : Fin s → Fin R),
    (∀ i : Fin s, k ≤ i.val → K i = true → G i = Q (t i)) →
    det (fun i j =>
      if i.val < k ∧ K i = true then finSum (fun r : Fin R => P i r * Q r j)
      else G i j) = 0
  | 0, _, G, t, htail => by
    obtain ⟨a, b, hab, hKa, hKb, htab⟩ := pigeonhole_mask K t hgt
    have ha : G a = Q (t a) := htail a (Nat.zero_le _) hKa
    have hb : G b = Q (t b) := htail b (Nat.zero_le _) hKb
    apply det_eq_zero_of_eq_rows _ hab
    intro j
    have h0a : ¬ (a.val < 0 ∧ K a = true) := by omega
    have h0b : ¬ (b.val < 0 ∧ K b = true) := by omega
    simp only [h0a, h0b, ↓reduceIte]
    rw [ha, hb, htab]
  | k + 1, hk, G, t, htail => by
    let idx : Fin s := ⟨k, hk⟩
    cases hKidx : K idx with
    | false =>
      have heq : (fun i j => if i.val < k + 1 ∧ K i = true then finSum (fun r => P i r * Q r j) else G i j) =
          (fun i j => if i.val < k ∧ K i = true then finSum (fun r => P i r * Q r j) else G i j) := by
        funext i j
        by_cases hi : i = idx
        · rw [hi]; simp [hKidx]
        · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
          by_cases hlt : i.val < k
          · simp [hlt, hiff.mpr hlt]
          · simp [hlt, mt hiff.mp hlt]
      rw [heq]
      exact det_eq_zero_of_rank_rows_gt_aux P Q K hgt k (by omega) G t (fun i hi hKi => by
        have hne : i.val ≠ k := fun h => by
          have : i = idx := Fin.ext h
          rw [this, hKidx] at hKi; contradiction
        exact htail i (by omega) hKi)
    | true =>
      let A : Fin s → Fin s → Int :=
        fun i j => if i.val < k ∧ K i = true then finSum (fun r => P i r * Q r j) else G i j
      have hupd : (fun i j => if i.val < k + 1 ∧ K i = true then finSum (fun r => P i r * Q r j) else G i j) =
          update A idx (fun j => finSum (fun r : Fin R => P idx r * Q r j)) := by
        funext i j; simp only [update, A]
        by_cases hi : i = idx
        · rw [hi]; simp [idx, hKidx]
        · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
          by_cases hlt : i.val < k
          · simp [hi, hlt, hiff.mpr hlt]
          · simp [hi, hlt, mt hiff.mp hlt]
      rw [hupd, det_update_finSum]
      apply finSum_eq_zero; intro r
      rw [det_update_smul]
      have hrec : det (update A idx (Q r)) = 0 := by
        have hmat : update A idx (Q r) =
            (fun i j => if i.val < k ∧ K i = true then finSum (fun r' => P i r' * Q r' j)
              else update G idx (Q r) i j) := by
          funext i j; simp only [update, A]
          by_cases hi : i = idx
          · rw [hi]; simp [idx]
          · simp [hi]
        rw [hmat]
        exact det_eq_zero_of_rank_rows_gt_aux P Q K hgt k (by omega)
          (update G idx (Q r)) (update t idx r) (fun i hi hKi => by
            by_cases hix : i = idx
            · rw [hix]; simp [update]
            · have hne : i.val ≠ k := fun h => hix (Fin.ext h)
              simp only [update, hix, ↓reduceIte]
              exact htail i (by omega) hKi)
      rw [hrec, Int.mul_zero]

theorem det_eq_zero_of_rank_rows_gt {s R : Nat}
    (P : Fin s → Fin R → Int) (Q : Fin R → Fin s → Int)
    (G : Fin s → Fin s → Int) (K : Fin s → Bool) (hgt : R < finCount K) :
    det (mixRows K (fun i j => finSum (fun r : Fin R => P i r * Q r j)) G) = 0 := by
  have h0 : 0 < R ∨ R = 0 := by omega
  cases h0 with
  | inr hR0 =>
    subst hR0
    obtain ⟨a, hKa⟩ := exists_true_of_finCount_pos K hgt
    have heq : mixRows K (fun i j => finSum (fun r : Fin 0 => P i r * Q r j)) G =
        update (mixRows K (fun i j => finSum (fun r : Fin 0 => P i r * Q r j)) G) a (fun _ => 0) := by
      funext i j; simp only [update, mixRows]
      by_cases hia : i = a
      · rw [hia]; simp [hKa, finSum]
      · simp [hia]
    rw [heq, det_update_zero]
  | inl hRpos =>
    let t0 : Fin s → Fin R := fun _ => ⟨0, hRpos⟩
    have h := det_eq_zero_of_rank_rows_gt_aux P Q K hgt s (Nat.le_refl s) G t0 (fun i hi => by
      have := i.isLt; omega)
    have hmat : mixRows K (fun i j => finSum (fun r : Fin R => P i r * Q r j)) G =
        (fun i j => if i.val < s ∧ K i = true then finSum (fun r : Fin R => P i r * Q r j) else G i j) := by
      funext i j; simp only [mixRows, i.isLt, true_and]; split <;> rfl
    rw [hmat]
    exact h

end ATGCS
