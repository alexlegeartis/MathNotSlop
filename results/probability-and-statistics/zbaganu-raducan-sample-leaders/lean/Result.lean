import Bound
import IntervalLaw
import StrictRanks
import IndependentLaw
open MeasureTheory Set Filter Topology
namespace ZR
noncomputable section
/-- The actual componentwise Euclidean-law form, including atoms. -/
theorem euclidean_full_bound (d : ℕ) (μ : Measure (Fin d→ℝ)) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 3≤n) :
    (1-1/(n:ℝ))*a (coordOrder d) μ n*b (coordOrder d) μ n-
      16*(n:ℝ)*(n-1)/((n:ℝ)-2)^3≤c (coordOrder d) μ n := full_bound (coordOrder d) μ n hn
theorem euclidean_order_property (d : ℕ) (μ : Measure (Fin d→ℝ)) [IsProbabilityMeasure μ]
    (ha : 0<liminf (a (coordOrder d) μ) atTop) (hb : 0<liminf (b (coordOrder d) μ) atTop) :
    0<liminf (c (coordOrder d) μ) atTop := order_property (coordOrder d) μ ha hb
/-- Exact strict counterexample in the source's bounded measurable interval-image class. -/
theorem interval_counterexample : ∃ f : ℝ→ℝ×ℝ,
    Measurable f ∧ Set.InjOn f (Icc 0 1) ∧
    (∀ u∈Icc 0 1,(f u).1∈Icc 0 1 ∧ (f u).2∈Icc 0 1) ∧
    Tendsto (a pairOrder (uniform01.map f)) atTop (𝓝 (1/2)) ∧
    Tendsto (b pairOrder (uniform01.map f)) atTop (𝓝 (1/2)) ∧
    Tendsto (c pairOrder (uniform01.map f)) atTop (𝓝 (1/3)) := by
  refine ⟨curve,curve_meas,curve_injective,curve_bounded,?_⟩
  rw [curve_law]
  exact seg_limits
theorem strict_product_failure : liminf (a pairOrder segLaw) atTop * liminf (b pairOrder segLaw) atTop < liminf (c pairOrder segLaw) atTop := by
  rw [seg_limits.1.liminf_eq,seg_limits.2.1.liminf_eq,seg_limits.2.2.liminf_eq]
  norm_num
theorem independent_exact (d : ℕ) (ν : Fin (d+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
    0<liminf (a (coordOrder (d+1)) (coordLaw ν)) atTop ↔ ∃ i,∀ j,j≠i→TopAtom (ν j) := by
  constructor
  · intro h
    have H := (coord_criterion ν).mp h
    by_cases e : ∃ i,¬TopAtom (ν i)
    · obtain ⟨i,hi⟩ := e
      exact ⟨i,fun j hj=>(H j i hj).resolve_right hi⟩
    · push_neg at e
      exact ⟨0,fun j _=>e j⟩
  · rintro ⟨i,hi⟩; exact coord_positive_of_exception ν i hi
theorem literal_infinite_failure : infiniteLaw.support.Infinite ∧
    0<liminf (a pairOrder (infiniteLaw.prod infiniteLaw)) atTop := by
  refine ⟨infinite_support,?_⟩
  rw [infinite_counterexample.liminf_eq]
  norm_num
end
end ZR
