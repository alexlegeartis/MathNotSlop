import Laplace

namespace ST
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

theorem weight_cont (μ : ℝ) : ContinuousOn (fun s : ℝ => s^(μ-1)) U :=
  continuousOn_id.rpow_const (fun s hs=>Or.inl (show 0<s from hs).ne')

theorem ratio_strict_mono (hA : StrictConcaveOn ℝ U (Real.log ∘ A))
    {μ : ℝ} (hμ : 1<μ) : StrictMonoOn (ratio μ) (Ici 0) := by
  intro x hx y hy hxy
  have hm : 0<μ := by linarith
  obtain ⟨c,hc,hlo,hhi⟩ := crossing hA hx hxy (dens_integrable hx) (dens_integrable hy)
    (dens_integral hx) (dens_integral hy)
  have he := strict_expectation (p:=dens x) (q:=dens y) (w:=fun s=>s^(μ-1))
    (dens_integrable hx) (dens_integrable hy) (dens_moment_integrable hm hx) (dens_moment_integrable hm hy)
    (dens_cont hx) (dens_cont hy) (weight_cont μ)
    ((dens_integral hx).trans (dens_integral hy).symm)
    (fun s hs t _ hst => Real.rpow_lt_rpow (show 0<s from hs).le hst (by linarith))
    hc hlo hhi
  rw [ratio_moment hm hx,ratio_moment hm hy]
  exact mul_lt_mul_of_pos_left he (div_pos (Real.Gamma_pos_of_pos (by linarith)) (by norm_num))

theorem ratio_strict_anti (hA : StrictConcaveOn ℝ U (Real.log ∘ A))
    {μ : ℝ} (hμ : 0<μ) (hμ1 : μ<1) : StrictAntiOn (ratio μ) (Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨c,hc,hlo,hhi⟩ := crossing hA hx hxy (dens_integrable hx) (dens_integrable hy)
    (dens_integral hx) (dens_integral hy)
  have hix : IntegrableOn (fun s=>-(s^(μ-1))*dens x s) U := by
    convert (dens_moment_integrable hμ hx).neg using 1
    funext s; simp
  have hiy : IntegrableOn (fun s=>-(s^(μ-1))*dens y s) U := by
    convert (dens_moment_integrable hμ hy).neg using 1
    funext s; simp
  have he := strict_expectation (p:=dens x) (q:=dens y) (w:=fun s=>-(s^(μ-1)))
    (dens_integrable hx) (dens_integrable hy) hix hiy
    (dens_cont hx) (dens_cont hy) (weight_cont μ).neg
    ((dens_integral hx).trans (dens_integral hy).symm)
    (fun s hs t _ hst => neg_lt_neg (Real.rpow_lt_rpow_of_neg (show 0<s from hs) hst (by linarith)))
    hc hlo hhi
  simp only [neg_mul,integral_neg,neg_lt_neg_iff] at he
  rw [ratio_moment hμ hx,ratio_moment hμ hy]
  exact mul_lt_mul_of_pos_left he (div_pos (Real.Gamma_pos_of_pos (by linarith)) (by norm_num))

end
end ST
