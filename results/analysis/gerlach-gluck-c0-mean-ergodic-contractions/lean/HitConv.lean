import HitMass
import Markov
open Finset
namespace GG
lemma hit_conv {Q : ℕ → ℕ → ℝ} (h : Stochastic Q) (j n i : ℕ) :
    p Q n i j = ∑ t ∈ range (n+1), hitMass Q j t i * p Q (n-t) j j := by
  induction n generalizing i with
  | zero => simp [p,hitMass]
  | succ n ih =>
    rw [sum_range_succ']
    by_cases hi : i=j
    · subst i; simp [hitMass]
    simp only [hitMass,if_neg hi,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub]
    have sm (t : ℕ) : Summable (fun k => Q i k * hitMass Q j t k) := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (h.1 i k) (hit_pos h j t k)) ?_ (h.2 i).1
      intro k
      exact mul_le_of_le_one_right (h.1 i k)
        ((single_le_sum (fun x _ => hit_pos h j x k) (mem_range.mpr (Nat.lt_succ_self t))).trans
          (hit_partial h j (t+1) k))
    have H : HasSum (fun k => ∑ t ∈ range (n+1), Q i k * hitMass Q j t k * p Q (n-t) j j)
        (∑ t ∈ range (n+1), (∑' k, Q i k * hitMass Q j t k) * p Q (n-t) j j) :=
      hasSum_sum (f:=fun t k => Q i k * hitMass Q j t k * p Q (n-t) j j)
        (fun t _ => (sm t).hasSum.mul_right _)
    rw [←H.tsum_eq]
    change (∑' k, Q i k * p Q n k j) = _
    apply tsum_congr
    intro k
    rw [ih k,Finset.mul_sum]
    exact sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
theorem first_hit : FirstHitInput := by
  intro Q h i j
  exact ⟨fun t => hitMass Q j t i,fun t => hit_pos h j t i,
      (hit_total h j i).1,(hit_total h j i).2,fun n => hit_conv h j n i⟩
end GG
