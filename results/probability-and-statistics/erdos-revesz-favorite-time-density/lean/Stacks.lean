import Edges
namespace ER
abbrev Stack := ℤ → ℕ → Bool
def follows (f : Path) (s : Stack) : Prop :=
  ∀ i, s (f i) (occ f i (f i)) = decide (f (i+1) = f i + 1)
def scount (s : Stack) (y : ℤ) (b : Bool) (n : ℕ) :=
  ((Finset.range n).filter fun j => s y j = b).card
lemma scount_step (s : Stack) (y : ℤ) (b : Bool) (n : ℕ) :
    scount s y b (n+1) = scount s y b n + if s y n = b then 1 else 0 := by
  by_cases h : s y n = b <;> simp [scount,Finset.range_add_one,Finset.filter_insert,h]
lemma departures {s : Stack} {f : Path} (hs : follows f s)
    (h : ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1) (y : ℤ) (t : ℕ) :
    up f t (y+1) = scount s y true (occ f t y) ∧
    down f t (y-1) = scount s y false (occ f t y) := by
  induction t with
  | zero => simp [up,down,occ_zero,scount]
  | succ t ih =>
    rw [up_step,down_step,ih.1,ih.2,occ_succ]
    by_cases e : f t = y
    · subst y
      rw [if_pos rfl,scount_step,scount_step,hs t]
      rcases h t with a|a <;> simp [a] <;> omega
    · simp [e]
lemma occ_last {f : Path} {i t : ℕ} {y : ℤ} (hi : i < t) (e : f i = y)
    (hl : ∀ j, i < j → j < t → f j ≠ y) : occ f i y + 1 = occ f t y := by
  change i+1 ≤ t at hi
  induction t, hi using Nat.le_induction with
  | base => simp [occ_succ,e]
  | succ t ht ih =>
    rw [occ_succ,if_neg (hl t ht (Nat.lt_succ_self _)),add_zero]
    exact ih (fun j hj h => hl j hj (Nat.lt_succ_of_lt h))
end ER
