import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
namespace OSP.Erdos413

def truncated : List ℝ → ℕ → ℝ
  | [], _ => 1
  | _ :: _, 0 => 1
  | a :: xs, k+1 => truncated xs (k+1) - a * truncated xs k

def absent : List ℝ → ℝ
  | [] => 1
  | a :: xs => (1-a) * absent xs

theorem absent_range (xs : List ℝ) (hx : ∀ a ∈ xs, a ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ absent xs ∧ absent xs ≤ 1 := by
  induction xs with
  | nil => simp [absent]
  | cons a xs ih =>
    have ha := hx a (by simp)
    obtain ⟨hl,hu⟩ := ih (fun b hb => hx b (by simp [hb]))
    simp only [absent]
    exact ⟨mul_nonneg (sub_nonneg.mpr ha.2) hl,
      mul_le_one₀ (sub_le_self 1 ha.1) hl hu⟩

theorem weighted_bonferroni (xs : List ℝ) (hx : ∀ a ∈ xs, a ∈ Set.Icc (0:ℝ) 1) :
    (∀ k : ℕ, absent xs ≤ truncated xs (2*k)) ∧
    (∀ k : ℕ, truncated xs (2*k+1) ≤ absent xs) := by
  induction xs with
  | nil => simp [absent,truncated]
  | cons a xs ih =>
    have ha := hx a (by simp)
    have ht : ∀ b ∈ xs, b ∈ Set.Icc (0:ℝ) 1 := fun b hb => hx b (by simp [hb])
    obtain ⟨hEven,hOdd⟩ := ih ht
    constructor
    · intro k
      cases k with
      | zero => simpa [truncated] using (absent_range (a::xs) hx).2
      | succ k =>
        have hk : 2 * (k+1) = (2*k+1)+1 := by omega
        rw [hk, truncated, absent, sub_mul, one_mul]
        apply sub_le_sub
        · rw [← hk]
          exact hEven (k+1)
        · exact mul_le_mul_of_nonneg_left (hOdd k) ha.1
    · intro k
      rw [truncated, absent, sub_mul, one_mul]
      exact sub_le_sub (hOdd k) (mul_le_mul_of_nonneg_left (hEven k) ha.1)

#print axioms weighted_bonferroni
end OSP.Erdos413
