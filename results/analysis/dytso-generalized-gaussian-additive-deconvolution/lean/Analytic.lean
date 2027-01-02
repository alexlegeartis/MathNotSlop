import Growth
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace DG
theorem law_exp_int {p : ℝ} (hp : 2<p) (v : ℝ) :
    Integrable (fun x : ℝ => Real.exp (v*x)) (law p 1) := by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul' (by exact (den_cont (by linarith : 0≤p) 1).measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have H := (expw_int hp v).div_const (mass p 1)
  apply H.congr
  exact ae_of_all _ fun x => by
    change w p 1 x * Real.exp (v*x) / mass p 1 =
      (ENNReal.ofReal (den p 1 x)).toReal • Real.exp (v*x)
    rw [ENNReal.toReal_ofReal (den_pos (by linarith : 0<p) zero_lt_one x).le,smul_eq_mul,den]
    ring

theorem F_entire {p : ℝ} (hp : 2<p) : AnalyticOnNhd ℂ (F p 1) univ := by
  have hs : integrableExpSet id (law p 1) = univ := by
    apply Set.eq_univ_of_forall
    intro v
    exact law_exp_int hp v
  have hA (z : ℂ) : AnalyticAt ℂ (complexMGF id (law p 1)) z := by
    apply analyticAt_complexMGF
    simp [hs]
  have hF : F p 1 = fun z => complexMGF id (law p 1) (z*Complex.I)*(mass p 1:ℂ) := by
    funext z
    change F p 1 z = CF (law p 1) z * (mass p 1:ℂ)
    rw [CF_law (by linarith : 0<p) zero_lt_one]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mass_pos (by linarith : 0<p) zero_lt_one).ne')).symm
  rw [hF]
  intro z hz
  have hh : AnalyticAt ℂ (fun u : ℂ => u*Complex.I) z :=
    analyticAt_id.mul analyticAt_const
  have HH := AnalyticAt.comp (f := fun u : ℂ => u*Complex.I) (x:=z) (hA (z*Complex.I)) hh
  exact HH.mul analyticAt_const

theorem F_even (p a : ℝ) (z : ℂ) : F p a (-z) = F p a z := by
  unfold F
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp (Homeomorph.neg ℝ).measurableEmbedding]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Function.comp_def,w_even,Complex.ofReal_neg]
    congr 2
    ring

theorem nonzero_punctured {p : ℝ} (hp : 2<p) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, F p 1 u ≠ 0 := by
  by_contra h
  have hh : ∃ᶠ u in 𝓝[≠] z, F p 1 u = 0 := (Filter.not_eventually.mp h).mono (fun _ hu => not_not.mp hu)
  have E := (F_entire hp).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) hh (mem_univ (0:ℂ))
  exact F_zero_ne (by linarith : 0<p) zero_lt_one E

theorem real_nonzero_punctured {p : ℝ} (hp : 2<p) (t : ℝ) :
    ∀ᶠ (s : ℝ) in 𝓝[≠] t, F p 1 (s:ℂ) ≠ 0 := by
  have h : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[≠] t) (𝓝[≠] (t:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa only [Set.mem_compl_iff,Set.mem_singleton_iff,Complex.ofReal_inj] using hs
  exact h.eventually (nonzero_punctured hp (t:ℂ))
end DG
