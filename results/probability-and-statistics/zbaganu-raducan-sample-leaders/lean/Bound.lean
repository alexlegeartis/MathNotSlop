import Mark
import Assembly
import Limits
open MeasureTheory Set Filter Topology
namespace ZR
noncomputable section
variable {X : Type*} [MeasurableSpace X] (O : MOrder X) (μ : Measure X) [IsProbabilityMeasure μ]
lemma marked_bound (j : ℕ) :
    (1-1/(j+3:ℝ))*a O μ (j+3)*b O μ (j+3)-16*(j+3:ℝ)*(j+2)/(j+1:ℝ)^3≤c O μ (j+3) := by
  have H := assembled (markOrder O) (μ.prod U) j
  rw [a_mark O μ,b_mark O μ,c_mark O μ] at H
  exact H
/-- The finite-sample bound holds for every measurable partial order and every probability law. -/
theorem full_bound (n : ℕ) (hn : 3≤n) :
    (1-1/(n:ℝ))*a O μ n*b O μ n-16*(n:ℝ)*(n-1)/((n:ℝ)-2)^3≤c O μ n := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+3 := ⟨n-3,by omega⟩
  convert marked_bound O μ j using 1 <;> push_cast <;> ring
/-- This answers the leader+minimum question for the actual law, including atoms. -/
theorem lower_liminf : liminf (a O μ) atTop*liminf (b O μ) atTop≤liminf (c O μ) atTop :=
  LeadersScalar.lower_limit (fun n=>(a_bounds O μ n).1) (fun n=>(b_bounds O μ n).1)
    (fun n=>(c_bounds O μ n).2) (fun n=>(a_bounds O μ n).2) (fun n=>(b_bounds O μ n).2) (marked_bound O μ)
theorem order_property (ha : 0<liminf (a O μ) atTop) (hb : 0<liminf (b O μ) atTop) :
    0<liminf (c O μ) atTop := (mul_pos ha hb).trans_le (lower_liminf O μ)
end
end ZR
