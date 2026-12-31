import Gaussian
import Operator
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

theorem volume_nonzero_univ : (volume : Measure ℝ) Set.univ ≠ 0 := by
  intro hh
  have he : (volume : Measure ℝ) (Set.Icc 0 1) = 0 := measure_mono_null (Set.subset_univ _) hh
  rw [Real.volume_Icc] at he
  norm_num at he

theorem not_ae_zero_vol {f : ℝ → ℝ≥0∞} (hf : ∀ t, f t ≠ 0) : ¬ (f =ᵐ[(volume : Measure ℝ)] 0) := by
  intro hz
  have hh : ∀ᵐ t ∂(volume : Measure ℝ), False := hz.mono (fun x hx => hf x hx)
  apply volume_nonzero_univ
  simpa using ae_iff.mp hh

theorem lp_eq_zero_ae_zero {μ : Measure ℝ} {p : ℝ} (hp : 0<p) {f : ℝ → ℝ≥0∞}
    (hf : f =ᵐ[μ] 0) : lp μ p f=0 := by
  have hh : (∫⁻ x, (f x)^p ∂μ)=0 := by
    calc
      _ = ∫⁻ x : ℝ, (0:ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hf] with x hx
        rw [show f x=0 from hx,ENNReal.zero_rpow_of_pos hp]
      _ = _ := by simp
  rw [lp,hh,ENNReal.zero_rpow_of_pos (by positivity : 0<p⁻¹)]

theorem positive_unit (p : ℝ) (hp : 0<p) :
    ∃ f : ℝ → ℝ≥0∞, Unit volume p f ∧ ∀ t, f t ≠ 0 := by
  let f : ℝ → ℝ≥0∞ := fun t => e (-t^2)
  have hm : AEMeasurable f volume := (e_measurable.comp (by fun_prop)).aemeasurable
  have hf0 : lp volume p f ≠ 0 := by
    intro hz
    exact not_ae_zero_vol (fun t => e_ne_zero (-t^2)) (lp_zero_ae hp hm hz)
  have hfint : (∫⁻ x, (f x)^p) ≠ ∞ := by
    have hh (t : ℝ) : (f t)^p = e (-p*t^2+0*t) := by unfold f;rw [e_rpow];congr 1;ring
    simp_rw [hh]
    exact integral_exp_quadratic p 0 hp
  have hft : lp volume p f ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by positivity : 0≤p⁻¹) hfint).ne
  refine ⟨normal volume p f,normal_unit hp ⟨hm,hft⟩ hf0,?_⟩
  intro t
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hft) (e_ne_zero _)

theorem reflect_preserving (v : ℝ) : MeasurePreserving (fun t : ℝ => v-t) volume volume := by
  exact Measure.measurePreserving_sub_left (volume : Measure ℝ) v

theorem conv_nonzero_pointwise {r : ℝ} (hr : 0<r) {k f : ℝ → ℝ≥0∞}
    (hk : AEMeasurable k volume) (hkn : lp volume r k ≠ 0)
    (hf : AEMeasurable f volume) (hfp : ∀ t, f t≠0) (v : ℝ) : conv k f v ≠ 0 := by
  intro hz
  have hcomp := hk.comp_quasiMeasurePreserving (reflect_preserving v).quasiMeasurePreserving
  have hzero := (lintegral_eq_zero_iff' (hcomp.mul hf)).mp hz
  have he : (fun t : ℝ => k (v-t)) =ᵐ[(volume : Measure ℝ)] 0 := by
    filter_upwards [hzero] with t ht
    rcases mul_eq_zero.mp ht with hh | hh
    · exact hh
    · exact False.elim (hfp t hh)
  have hh := (reflect_preserving v).quasiMeasurePreserving.ae_eq he
  apply hkn
  apply lp_eq_zero_ae_zero hr
  filter_upwards [hh] with t ht
  change k (v-(v-t))=0 at ht
  rwa [show v-(v-t)=t by ring] at ht

theorem best_positive (KS : ConvolutionTheorem) {p q r : ℝ} {k : ℝ → ℝ≥0∞}
    (hp : Admissible p q r) (hk : Good volume r k) (hn : lp volume r k ≠ 0) :
    0 < best p q k := by
  have hp0 : 0<p := by have := hp.1;linarith
  have hq0 : 0<conj q := by have := conj_range hp.2.1;linarith
  have hr0 : 0<r := by have := hp.2.2.1;linarith
  obtain ⟨f,hf,hpos⟩ := positive_unit p hp0
  have hgood := KS.closure p q r hp k f hk hf
  have hv : lp volume (conj q) (conv k f) ≠ 0 := by
    intro hz
    exact not_ae_zero_vol (conv_nonzero_pointwise hr0 hk.1 hn hf.1 hpos)
      (lp_zero_ae hq0 hgood.1 hz)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hv) (conv_unit_le_best KS hp hk hf)

theorem originalBest_pos (KS : ConvolutionTheorem) {K : Kernel} {p q s A1 A2 : ℝ}
    (hk : KernelOK s K) (hp : Params p q s A1 A2) : 0<originalBest p q s A1 A2 K := by
  have ⟨hg,hn⟩ := hk.good_h hp
  rw [originalBest_eq hk.1 hp]
  exact best_positive KS (admissible_rr hp.1 hp.2.1 hp.2.2.1) hg hn

end PV
