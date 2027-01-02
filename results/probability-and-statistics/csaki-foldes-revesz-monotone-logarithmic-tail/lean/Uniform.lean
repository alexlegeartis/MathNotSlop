import Final
import Mathlib.MeasureTheory.Function.UniformIntegrable
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal
noncomputable section
namespace CFR
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable (X:ℕ→Ω→ℝ) (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
variable (hl:∀ i,μ.map (X i)=gaussianReal 0 1)
include hm hi hl in
lemma not_uniform_integrable (L:LevyInput Ω) :
    ¬ UniformIntegrable (average (μ:=μ) X) 1 μ := by
  intro H
  have K := tendsto_Lp_finite_of_tendsto_ae
    (p:=1) (g:=fun _ : Ω => (0:ℝ)) le_rfl (by norm_num)
    H.aestronglyMeasurable (memLp_const (0:ℝ))
    H.unifIntegrable (ae_average_zero X hm hi hl L)
  have E (n:ℕ) : eLpNorm (average (μ:=μ) X n - (fun _ : Ω => (0:ℝ))) 1 μ =
      ENNReal.ofReal (∫ ω,average (μ:=μ) X n ω ∂μ) := by
    have Hn (ω:Ω) : 0 ≤ average (μ:=μ) X n ω := by
      by_cases h : n=0
      · simp [h,average]
      · exact average_nonneg X (by omega) ω
    have hInt : Integrable (average (μ:=μ) X n) μ := (T_int X hm n).div_const _
    rw [show (fun _ : Ω => (0:ℝ)) = 0 by rfl,sub_zero,eLpNorm_one_eq_lintegral_enorm,
      ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ Hn)]
    apply lintegral_congr
    intro ω
    exact Real.enorm_of_nonneg (Hn ω)
  simp_rw [E] at K
  have K' : Tendsto (fun n=>ENNReal.ofReal (∫ ω,average (μ:=μ) X n ω ∂μ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp (mean_average X hm hi hl)
  exact zero_ne_one (tendsto_nhds_unique K K')
end CFR
