import Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Real
open Finset
noncomputable section
namespace GG
def hitMass (Q : ℕ → ℕ → ℝ) (j : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i=j then 1 else 0
  | n+1 => fun i => if i=j then 0 else ∑' k, Q i k * hitMass Q j n k
variable {Q : ℕ → ℕ → ℝ} (h : Stochastic Q) (j : ℕ)
include h
lemma hit_pos (n i : ℕ) : 0 ≤ hitMass Q j n i := by
  induction n generalizing i with
  | zero => simp only [hitMass]; split <;> simp
  | succ n ih =>
    simp only [hitMass]
    split
    · exact le_rfl
    exact tsum_nonneg fun k => mul_nonneg (h.1 i k) (ih k)
lemma hit_partial (n i : ℕ) : ∑ t ∈ range n, hitMass Q j t i ≤ 1 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    by_cases hi : i=j
    · subst i; simp [hitMass]
    simp only [hitMass,if_neg hi,add_zero]
    have sm (t : ℕ) (ht : t ∈ range n) : Summable (fun k => Q i k * hitMass Q j t k) := by
      apply Summable.of_nonneg_of_le (fun k => mul_nonneg (h.1 i k) (hit_pos h j t k)) _ (h.2 i).1
      intro k
      exact mul_le_of_le_one_right (h.1 i k)
        ((single_le_sum (fun x _ => hit_pos h j x k) ht).trans (ih k))
    have H : HasSum (fun k => ∑ t ∈ range n, Q i k * hitMass Q j t k)
        (∑ t ∈ range n, ∑' k, Q i k * hitMass Q j t k) :=
      hasSum_sum (f:=fun t k => Q i k * hitMass Q j t k) (fun t ht => (sm t ht).hasSum)
    rw [←H.tsum_eq,←(h.2 i).2]
    apply H.summable.tsum_le_tsum _ (h.2 i).1
    intro k
    rw [←Finset.mul_sum]
    exact mul_le_of_le_one_right (h.1 i k) (ih k)
lemma hit_total (i : ℕ) :
    Summable (fun n => hitMass Q j n i) ∧ ∑' n, hitMass Q j n i ≤ 1 :=
  ⟨summable_of_sum_range_le (fun n => hit_pos h j n i) (fun n => hit_partial h j n i),
   Real.tsum_le_of_sum_range_le (fun n => hit_pos h j n i) (fun n => hit_partial h j n i)⟩
end GG
