import ATGCS.MultipartiteGap
import ATGCS.RankCollapse
namespace ATGCS
/-- For positive r, the last block has index floor((r-1)/k). -/
def used (r k : Nat) := (r-1)/k + 1

theorem used_spec {r k : Nat} (hr : 0 < r) (hk : 0 < k) :
    (used r k - 1)*k < r ∧ r ≤ used r k*k := by
  have a := Nat.div_add_mod (r-1) k
  have b := Nat.mod_lt (r-1) hk
  unfold used
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.mul_comm ((r-1)/k)]
  omega

theorem used_le {r k R : Nat} (hr : 0 < r) (hk : 0 < k) (h : r ≤ R*k) :
    used r k ≤ R := by
  have a := (used_spec hr hk).1
  apply Classical.byContradiction; intro hno
  have b := Nat.mul_le_mul_right k (show R ≤ used r k - 1 by omega)
  omega

theorem budget_exact {r k R : Nat} (hr : 0 < r) (hk : 0 < k) (h : r = R*k) :
    used r k = R := by
  have a := used_le hr hk (Nat.le_of_eq h)
  have b := (used_spec hr hk).2
  apply Nat.le_antisymm a
  apply Classical.byContradiction; intro hn
  have t := Nat.mul_lt_mul_of_pos_right (show used r k < R by omega) hk
  omega

theorem divisible_actual {r k : Nat} (hr : 0 < r) (hk : 0 < k) (hd : k ∣ r) :
    r = used r k * k := by
  obtain ⟨q,hq⟩ := hd
  rw [budget_exact hr hk (hq.trans (Nat.mul_comm k q))]
  exact hq.trans (Nat.mul_comm k q)

theorem budget_regression : used 6 4 = 2 ∧ 2 ∣ 6 ∧ used 6 2 = 3 ∧ 6 ≠ 4*2 := by decide

def headOf {r k : Nat} (hr : 0 < r) (hk : 0 < k) (i : Fin (used r k)) : Fin r :=
  ⟨i.val*k, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k (show i.val ≤ used r k - 1 by omega))
    (used_spec hr hk).1⟩

theorem head_minor {r k : Nat} (hr : 0 < r) (hk : 0 < k) (M : Int)
    (i j : Fin (used r k)) :
    collapseZNum hk (used_spec hr hk).2 M (headOf hr hk i) (headOf hr hk j) =
    M^(k-1) * idMat (used r k) i j := by
  have idx (u : Fin (used r k)) : blockIdx hk (used_spec hr hk).2 (headOf hr hk u) = u := by
    apply Fin.ext
    exact Nat.mul_div_cancel _ hk
  have off (u : Fin (used r k)) : blockOff (k:=k) (headOf hr hk u) = 0 :=
    Nat.mul_mod_left _ _
  rw [collapseZNum_eval,idx,idx,off,off]
  by_cases h : i=j <;> simp [h,idMat]

theorem allCount (n : Nat) : finCount (fun _ : Fin n => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finCount, ih]

theorem head_minimal {r k t : Nat} (hr : 0 < r) (hk : 0 < k) (M : Int)
    (hM : M ≠ 0) (P : Fin r → Fin t → Int) (Q : Fin t → Fin r → Int)
    (hfac : ∀ i j, finSum (fun u => P i u * Q u j) =
      collapseZNum hk (used_spec hr hk).2 M i j) :
    used r k ≤ t := by
  let n := used r k
  have scale := det_scale_false_rows (M^(k-1)) (fun _ : Fin n => false) (idMat n) (idMat n)
  change det (fun i j => M^(k-1) * idMat n i j) =
    (M^(k-1)) ^ (finCountFalse (fun _ : Fin n => false)) * det (idMat n) at scale
  rw [det_idMat, Int.mul_one] at scale
  apply Classical.byContradiction; intro hn
  have z := det_eq_zero_of_rank_rows_gt (fun i => P (headOf hr hk i))
    (fun u j => Q u (headOf hr hk j)) (idMat n) (fun _ => true) (by rw [allCount]; omega)
  have eq : (fun i j => finSum (fun u => P (headOf hr hk i) u * Q u (headOf hr hk j))) =
      (fun i j => M^(k-1)*idMat n i j) := by
    funext i j
    rw [hfac,head_minor]
  change det (fun i j => finSum (fun u => P (headOf hr hk i) u * Q u (headOf hr hk j))) = 0 at z
  rw [eq,scale] at z
  exact Int.pow_ne_zero (Int.pow_ne_zero hM) z
end ATGCS
