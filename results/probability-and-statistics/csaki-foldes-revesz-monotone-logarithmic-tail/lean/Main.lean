import Final
import Levy
import Uniform
open MeasureTheory ProbabilityTheory Filter Topology Set Real Asymptotics
open scoped ENNReal NNReal
noncomputable section
namespace CFR
theorem levy_internal (Ω : Type*) [MeasurableSpace Ω] : LevyInput Ω := by
  intro μ _ X hm hi hs r _ x _
  exact levy_direct X hm hi hs r x

theorem full_unconditional {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ→Ω→ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, μ.map (X i)=gaussianReal 0 1) :
    StrictMono Blocks.a ∧ (∀ k:ℕ,0 < k→0<Blocks.a k) ∧
    Tendsto Blocks.a atTop atTop ∧
    Blocks.a =O[atTop] (fun k:ℕ=>Real.sqrt ((k:ℝ)*Real.log (Real.log (k:ℝ)))) ∧
    (∀ k:ℕ,0 < k→0<p (μ:=μ) X k) ∧
    Summable (fun k:ℕ=>1/((k:ℝ)^2*p (μ:=μ) X k)) ∧
    Summable (fun k:ℕ=>Real.log (k:ℝ)/((k:ℝ)^(3/2:ℝ)*p (μ:=μ) X k)) ∧
    μ {ω|∃ᶠ k in atTop,Blocks.a k<S X k ω}=1 ∧
    (∀ᵐ ω ∂μ,Tendsto (fun k=>average (μ:=μ) X k ω) atTop (𝓝 0)) ∧
    Tendsto (fun k=>∫ ω,average (μ:=μ) X k ω ∂μ) atTop (𝓝 1) :=
  full_counterexample X hm hi hl (levy_internal Ω)

/-- The actual countably infinite iid normal probability space, with the
classical one-sided Lévy argument proved internally. -/
theorem canonical_example :
    StrictMono Blocks.a ∧ (∀ k:ℕ,0 < k→0<Blocks.a k) ∧
    Tendsto Blocks.a atTop atTop ∧
    Blocks.a =O[atTop] (fun k:ℕ=>Real.sqrt ((k:ℝ)*Real.log (Real.log (k:ℝ)))) ∧
    (∀ k:ℕ,0 < k→0<p (μ:=μ₀) coords k) ∧
    Summable (fun k:ℕ=>1/((k:ℝ)^2*p (μ:=μ₀) coords k)) ∧
    Summable (fun k:ℕ=>Real.log (k:ℝ)/((k:ℝ)^(3/2:ℝ)*p (μ:=μ₀) coords k)) ∧
    μ₀ {ω|∃ᶠ k in atTop,Blocks.a k<S coords k ω}=1 ∧
    (∀ᵐ ω ∂μ₀,Tendsto (fun k=>average (μ:=μ₀) coords k ω) atTop (𝓝 0)) ∧
    Tendsto (fun k=>∫ ω,average (μ:=μ₀) coords k ω ∂μ₀) atTop (𝓝 1) :=
    full_unconditional (μ:=μ₀) coords coords_meas coords_indep coords_law
theorem not_uniform_unconditional {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ→Ω→ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, μ.map (X i)=gaussianReal 0 1) :
    ¬ UniformIntegrable (average (μ:=μ) X) 1 μ :=
  not_uniform_integrable X hm hi hl (levy_internal Ω)

theorem canonical_not_uniform :
    ¬ UniformIntegrable (average (μ:=μ₀) coords) 1 μ₀ :=
  not_uniform_integrable (μ:=μ₀) coords coords_meas coords_indep coords_law (levy_internal Ω₀)
end CFR

#print CFR.LevyInput
#check CFR.full_counterexample
#check CFR.canonical_example
#check CFR.average_literal
#check CFR.gaussian_moment3
#check CFR.gaussian_center
#check CFR.density_bound
#print axioms CFR.full_counterexample
#print axioms CFR.canonical_example
#print axioms CFR.coords_law
#print axioms CFR.coords_indep
#print axioms CFR.S_law
#print axioms CFR.B_law
#print axioms CFR.disjoint_events
#print axioms CFR.sum_event
#print axioms Blocks.a_strict
#print axioms Blocks.a_pos
#print axioms Blocks.a_tendsto
#print axioms Blocks.a_bigO
#print axioms Blocks.n_ratio
#print axioms Blocks.log_ratio
#print axioms Blocks.m_ratio
#print axioms Blocks.sum_pair
#print axioms CFR.lower_gauss
#print axioms CFR.upper_gauss
#print axioms CFR.prob_sums
#print axioms CFR.ae_cross
#print axioms CFR.prob_cross
#print axioms CFR.max_bound
#print axioms CFR.ae_initial
#print axioms CFR.ae_sum_zero
#print axioms CFR.mean_T
#print axioms CFR.ae_F_zero
#print axioms CFR.ae_endpoints
#print axioms CFR.path_limit
#print axioms CFR.ae_average_zero
#print axioms CFR.average_literal
#print axioms CFR.mean_average
#print axioms CFR.gaussian_moment3
#print axioms CFR.gaussian_center
#print axioms CFR.density_bound

#check CFR.full_unconditional
#check CFR.levy_internal
#check CFR.canonical_not_uniform
#print axioms CFR.symmetric_sum
#print axioms CFR.levy_direct
#print axioms CFR.levy_internal
#print axioms CFR.full_unconditional
#print axioms CFR.not_uniform_integrable
#print axioms CFR.canonical_not_uniform

#print axioms CFR.not_uniform_unconditional
