import Wythoff.Tests

namespace Wythoff
noncomputable section

def Z (n : Nat) := S n + n
def a (g : Bool) (n : Nat) := S n + oa g (Q n) - 2
def d (g : Bool) (n : Nat) := n + od g (Q n) - 4
def b (g : Bool) (n : Nat) := a g n + d g n
def P := a false

theorem S_grows {i j : Nat} (h : i ≤ j) : S i + (j-i) ≤ S j := by
  induction h with
  | refl => omega
  | @step j _ ih => have := S_gap j; rw [Nat.succ_eq_add_one]; omega

theorem S_ge (i : Nat) : i ≤ S i := by
  have := S_grows (Nat.zero_le i)
  rw [S_zero] at this
  omega

theorem Z_gap (i : Nat) : Z i + 2 ≤ Z (i+1) ∧ Z (i+1) ≤ Z i + 3 := by
  unfold Z
  have := S_gap i
  omega

theorem Z_grows {i j : Nat} (h : i ≤ j) : Z i + 2*(j-i) ≤ Z j := by
  unfold Z
  have := S_grows h
  omega

theorem Q_small {i : Nat} (hi : i < 11) : Q i = atQ (block 0) i := by
  simpa only [Nat.zero_add] using (rootFits i hi).symm

theorem S_small {i : Nat} (hi : i ≤ 11) : S i = span (block 0) i := by
  simpa only [Nat.zero_add, S_zero] using rootFits.shift hi

theorem Z_two : Z 2 = 5 := by
  unfold Z
  rw [S_small (by decide)]
  decide

theorem offsets (g : Bool) (n : Nat) :
    oa g (Q n) ≤ 4 ∧ od g (Q n) ≤ 6 ∧
    1 ≤ oa g (Q n) + od g (Q n) ∧ oa g (Q n) + od g (Q n) ≤ 9 := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := row_ok (q_lt n)
  cases g <;> simp only [oa, od, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem a_eq (g : Bool) (n : Nat) : a g n + 2 = S n + oa g (Q n) := by
  unfold a
  by_cases h : n < 2
  · rw [Q_small (by omega), S_small (by omega)]
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl <;> cases g <;> decide
  · have := S_ge n; omega

theorem d_eq (g : Bool) (n : Nat) : d g n + 4 = n + od g (Q n) := by
  unfold d
  by_cases h : n < 4
  · rw [Q_small (by omega)]
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> cases g <;> decide
  · omega

@[simp] theorem d_zero (n : Nat) : d false n = n := by simp [d, od]

theorem bounds (g : Bool) (n : Nat) :
    S n ≤ a g n + 2 ∧ a g n ≤ S n + 2 ∧ n ≤ d g n + 4 ∧ d g n ≤ n + 2 ∧
    Z n ≤ b g n + 5 ∧ b g n ≤ Z n + 3 := by
  have := offsets g n
  have := a_eq g n
  have := d_eq g n
  unfold Z b
  omega

namespace Fits
variable {n w i : Nat}

theorem L (h : Fits n w) (g : Bool) (hi : i < 11) :
    a g (n+i) + 2 = S n + left g w i := by
  rw [a_eq, h.shift (by omega), left, h i hi, Nat.add_assoc]

theorem D (h : Fits n w) (g : Bool) (hi : i < 11) :
    d g (n+i) + 4 = n + diff g w i := by
  rw [d_eq, diff, h i hi, Nat.add_assoc]

theorem R (h : Fits n w) (g : Bool) (hi : i < 11) :
    b g (n+i) + 6 = Z n + right g w i := by
  have := h.L g hi
  have := h.D g hi
  unfold b Z right
  omega

theorem low (h : Fits n w) (hc : closed w = true) :
    Fits (S n) (block (dest w 0)) := (h.extend hc (row_ok (q_lt n)).1).2

end Fits
end
end Wythoff
