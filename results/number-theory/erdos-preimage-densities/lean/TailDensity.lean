import SummablePowerful

open Filter Topology
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable

noncomputable def tailWeight (D : ℕ) : ℝ :=
  (∑' d, reciprocalPowerful d) - ∑ d ∈ Finset.range (D+1), reciprocalPowerful d

theorem reciprocalPowerful_nonneg (d : ℕ) : 0 ≤ reciprocalPowerful d := by
  unfold reciprocalPowerful
  split <;> positivity

theorem tailWeight_tendsto : Tendsto tailWeight atTop (𝓝 0) := by
  have H := reciprocalPowerful_summable.hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
  have K := tendsto_const_nhds.sub H (a := (∑' d, reciprocalPowerful d))
  change Tendsto (fun n : ℕ => (∑' d, reciprocalPowerful d) - ∑ d ∈ Finset.range (n+1), reciprocalPowerful d) atTop (𝓝 0)
  simpa [Function.comp_def] using K

theorem weightedTail_le (D N : ℕ) :
    (∑ d ∈ (Finset.range (N+1)).filter (fun j => D<j ∧ Powerful j), 1/(d:ℝ))
           ≤ tailWeight D := by
  classical
  let A := Finset.range (D+1)
  let B := (Finset.range (N+1)).filter (fun j => D<j ∧ Powerful j)
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxa hxb
    have H := (Finset.mem_filter.mp hxb).2.1
    have Q := Finset.mem_range.mp hxa
    omega
  have he : (∑ d ∈ B, 1/(d:ℝ)) = ∑ d ∈ B, reciprocalPowerful d := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [reciprocalPowerful,(Finset.mem_filter.mp hx).2.2]
  have h := reciprocalPowerful_summable.sum_le_tsum (A∪B)
    (fun d _ => reciprocalPowerful_nonneg d)
  rw [Finset.sum_union hd] at h
  change (∑ d ∈ B, 1/(d:ℝ)) ≤ _
  rw [he]
  unfold tailWeight
  change _ ≤ (∑' d, reciprocalPowerful d) - ∑ d ∈ A, reciprocalPowerful d
  linarith

theorem count_tail_le (D N : ℕ) :
    (((Finset.range N).filter
         (fun k => divisorProfile (k+1) (k+1) ≠ divisorProfile D (k+1))).card : ℝ)
           ≤ (N:ℝ) * tailWeight D := by
  classical
  let T := (Finset.range (N+1)).filter (fun j => D<j ∧ Powerful j)
  have h := tail_change_count D N
  have hr : (((Finset.range N).filter
         (fun k => divisorProfile (k+1) (k+1) ≠ divisorProfile D (k+1))).card : ℝ)
           ≤ ∑ d ∈ T, (↑(N/d : ℕ) : ℝ) := by
    exact_mod_cast h
  refine hr.trans ?_
  have H : (∑ d ∈ T, (N:ℝ)*(1/(d:ℝ))) ≤ (N:ℝ)*tailWeight D := by
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (weightedTail_le D N) (by positivity)
  refine (Finset.sum_le_sum fun d hd => ?_).trans H
  have hpos : (0:ℝ) < d := by exact_mod_cast powerful_pos (Finset.mem_filter.mp hd).2.2
  have H := Nat.div_mul_le_self N d
  have H' : (↑(N/d : ℕ) : ℝ)*(d:ℝ) ≤ N := by exact_mod_cast H
  rw [mul_one_div]
  exact (le_div_iff₀ hpos).2 H'

#print axioms tailWeight_tendsto
#print axioms count_tail_le
end ErdosMultiplicity
