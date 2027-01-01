import Mathlib.Probability.Kernel.CondDistrib
open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory
namespace Branch
lemma conditional_section {Ω β η : Type*} [MeasurableSpace Ω] [m : MeasurableSpace β]
    [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → β} {Y : Ω → η}
    (hx : Measurable X) (hy : Measurable Y)
    (h : μ.map (fun w => (X w,Y w)) = (μ.map X).prod (μ.map Y))
    {E : Set (β × η)} (he : MeasurableSet E) :
    μ[fun w => E.indicator (1 : β × η → ℝ) (X w,Y w) | m.comap X] =ᵐ[μ]
      fun w => (μ.map Y).real {y | (X w,y) ∈ E} := by
  have hd : condDistrib Y X μ =ᵐ[μ.map X] Kernel.const β (μ.map Y) :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hx hy
      (by rw [Measure.compProd_const,h])
  have hi : Integrable (E.indicator (1 : β × η → ℝ)) (μ.map fun w => (X w,Y w)) :=
    (integrable_const (1:ℝ)).indicator he
  refine (condExp_prod_ae_eq_integral_condDistrib' hx hy.aemeasurable hi).trans ?_
  filter_upwards [ae_of_ae_map hx.aemeasurable hd] with w hw
  change condDistrib Y X μ (X w) = Kernel.const β (μ.map Y) (X w) at hw
  rw [hw,Kernel.const_apply]
  have hs : MeasurableSet {y | (X w,y) ∈ E} :=
    (measurable_const.prodMk measurable_id) he
  exact integral_indicator_one hs
end Branch
