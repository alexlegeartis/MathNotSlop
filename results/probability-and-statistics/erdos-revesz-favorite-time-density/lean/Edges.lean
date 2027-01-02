import Base
namespace ER
def up (f : Path) (t : ℕ) (x : ℤ) :=
  ((Finset.range t).filter fun i => f i = x-1 ∧ f (i+1) = x).card
def down (f : Path) (t : ℕ) (x : ℤ) :=
  ((Finset.range t).filter fun i => f i = x+1 ∧ f (i+1) = x).card
lemma up_step (f : Path) (t : ℕ) (x : ℤ) : up f (t+1) x = up f t x +
    if f t = x-1 ∧ f (t+1) = x then 1 else 0 := by
  by_cases h : f t = x-1 ∧ f (t+1) = x <;> simp [up,Finset.range_add_one,Finset.filter_insert,h]
lemma down_step (f : Path) (t : ℕ) (x : ℤ) : down f (t+1) x = down f t x +
    if f t = x+1 ∧ f (t+1) = x then 1 else 0 := by
  by_cases h : f t = x+1 ∧ f (t+1) = x <;> simp [down,Finset.range_add_one,Finset.filter_insert,h]
variable {f : Path} (hz : f 0 = 0) (hs : ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1)
include hz hs in
theorem flux (t : ℕ) (x : ℤ) :
    up f t x + (if x ≤ 0 then 1 else 0) =
    down f t (x-1) + (if x ≤ f t then 1 else 0) := by
  induction t with
  | zero => simp [up,down,hz]
  | succ t ih =>
    rw [up_step,down_step]
    have s := hs t
    split_ifs at * <;> omega
include hz hs in
theorem arrivals (t : ℕ) (x : ℤ) :
    occ f (t+1) x = up f t x + down f t x + (if x = 0 then 1 else 0) := by
  induction t with
  | zero => simp [occ_succ,occ_zero,up,down,hz,eq_comm]
  | succ t ih =>
    rw [occ_succ,ih,up_step,down_step]
    have s := hs t
    split_ifs <;> omega
include hs in
theorem last_exit {i t : ℕ} (hit : i < t) (last : ∀ j, i < j → j ≤ t → f j ≠ f i) :
    (f i < f t → f (i+1) = f i+1) ∧ (f t < f i → f (i+1) = f i-1) := by
  have side : ∀ j, i < j → j ≤ t →
      (f (i+1) < f i ∧ f j < f i) ∨ (f i < f (i+1) ∧ f i < f j) := by
    intro j hj
    change i+1 ≤ j at hj
    induction j, hj using Nat.le_induction with
    | base => intro _; have s := hs i; omega
    | succ j hj ih =>
      intro h
      have a := ih (by omega)
      have b := last (j+1) (by omega) h
      have s := hs j
      omega
  have a := side t hit le_rfl
  have b := hs i
  omega
end ER
