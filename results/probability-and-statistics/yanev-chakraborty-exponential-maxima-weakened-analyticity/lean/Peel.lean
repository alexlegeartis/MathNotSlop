import Core
import Mathlib.Tactic
namespace Maxima

def SmallAt (h : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ, 0 < x → x < δ → |h x| ≤ ε*x^k

-- Take the generic Taylor-Peano input at EACH order j ≤ K.
theorem peel {h : ℝ → ℝ} {a : ℕ → ℝ} {K : ℕ}
    (tay : ∀ j ≤ K, SmallAt (fun x => h x -
      ∑ i ∈ Finset.range (j+1), a i * x^i) j)
    (a0 : a 0 = 0) (a1 : a 1 = 0)
    (exclude : ∀ j, 2 ≤ j → j ≤ K → ∀ b : ℝ, b ≠ 0 →
      SmallAt (fun x => h x - b*x^j) j → False) :
    SmallAt h K := by
  have vanish : ∀ j ≤ K, a j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hj2 : 2 ≤ j
      · by_contra hn
        apply exclude j hj2 hj _ hn
        have aux (x : ℝ) : ∑ i ∈ Finset.range j, a i * x^i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hij := Finset.mem_range.mp hi
          rw [ih i hij (hij.le.trans hj), zero_mul]
        simpa only [Finset.sum_range_succ, aux, zero_add] using tay j hj
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact a0
        · exact a1
  have aux (x : ℝ) : ∑ i ∈ Finset.range (K+1), a i * x^i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [vanish i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), zero_mul]
  simpa only [aux, sub_zero] using tay K le_rfl
end Maxima
