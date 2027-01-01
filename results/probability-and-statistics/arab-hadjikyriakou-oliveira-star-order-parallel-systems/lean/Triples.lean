import Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.SplitIfs
namespace ExpStar
noncomputable section
def tr (n : ℕ) (u v : ℝ) : Fin (n+3) → ℝ :=
  fun i => if i.val = 0 then 1 else if i.val = 1 then u else if i.val = 2 then v else 6
lemma tr_mono {n : ℕ} {u v : ℝ} (h : 1 ≤ u) (k : u ≤ v) (l : v ≤ 6) :
    Monotone (tr n u v) := by
  intro i j hij
  have he : i.val ≤ j.val := hij
  unfold tr
  split_ifs <;> first | omega | linarith
lemma tr_pos {n : ℕ} {u v : ℝ} (h : 0 < u) (k : 0 < v) :
    PositiveRates (tr n u v) := by
  intro i
  unfold tr
  split_ifs <;> linarith
lemma tr_sum (n : ℕ) (u v : ℝ) :
    (∑ i, tr n u v i) = 1 + (u + (v + (∑ _i : Fin n, (6:ℝ)))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [tr, Fin.val_succ, Nat.add_assoc,Nat.mod_eq_of_lt (by omega : 2<n+3)]
lemma tr_prod (n : ℕ) (u v : ℝ) :
    (∏ i, tr n u v i) = u * v * 6^n := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [tr, Fin.val_succ, Nat.add_assoc, mul_assoc,Nat.mod_eq_of_lt (by omega : 2<n+3)]
lemma tr_prefix (n k : ℕ) (u v : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (n+3) => i.val < k), tr n u v i) =
    (if 0 < k then 1 else 0) + ((if 1 < k then u else 0) + ((if 2 < k then v else 0) +
      (∑ i : Fin n, if i.val + 3 < k then (6:ℝ) else 0))) := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [tr, Fin.val_succ, Nat.add_assoc,Nat.mod_eq_of_lt (by omega : 2<n+3)]
lemma triple_example (n : ℕ) :
    Majorized (tr n 3 4) (tr n 2 5) ∧
    (∏ i, tr n 2 5 i) < ∏ i, tr n 3 4 i := by
  refine ⟨⟨tr_mono (by norm_num) (by norm_num) (by norm_num),
    tr_mono (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩, ?_⟩
  · rw [tr_sum,tr_sum]; ring
  · intro k _
    rw [tr_prefix,tr_prefix]
    split_ifs <;> first | omega | linarith
  · rw [tr_prod,tr_prod]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
end
end ExpStar
