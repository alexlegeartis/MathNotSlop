import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Set MeasureTheory
namespace Katona
lemma atomless {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [T2Space X] [HereditarilyLindelofSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (A : Set X) (ha : MeasurableSet A) (hp : 0 < μ A) :
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B < μ A := by
  let ν := μ.restrict A
  have htotal : ν univ = μ A := by simp [ν]
  have h : ¬ ν.support.Subsingleton := by
    intro hs
    have H := measure_union_le (μ:=ν) ν.support ν.supportᶜ
    rw [union_compl_self,htotal,hs.measure_zero ν,Measure.measure_compl_support,zero_add] at H
    exact hp.not_ge H
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp h
  obtain ⟨U,V,hu,hv,hxu,hyv,hd⟩ := t2_separation hxy
  have pu := (Measure.mem_support_iff_forall x).mp hx U (hu.mem_nhds hxu)
  have pv := (Measure.mem_support_iff_forall y).mp hy V (hv.mem_nhds hyv)
  have hl : ν U < ν univ := by
    apply (ENNReal.lt_add_right (measure_ne_top ν U) pv.ne').trans_le
    rw [← measure_union hd hv.measurableSet]
    exact measure_mono (subset_univ _)
  rw [htotal] at hl
  have he : ν U = μ (U ∩ A) := Measure.restrict_apply hu.measurableSet
  rw [he] at pu hl
  exact ⟨U ∩ A,inter_subset_right,hu.measurableSet.inter ha,pu,hl⟩
end Katona
