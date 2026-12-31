import Positive
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable def realRep (f : ℝ → ℝ≥0∞) : ℝ → ℝ := fun x => (f x).toReal

theorem realRep_nonneg (f : ℝ → ℝ≥0∞) (x : ℝ) : 0 ≤ realRep f x := ENNReal.toReal_nonneg

theorem realRep_ae {μ : Measure ℝ} {p : ℝ} (hp : 0<p) {f : ℝ → ℝ≥0∞}
    (hf : Good μ p f) : (fun x => ENNReal.ofReal (realRep f x)) =ᵐ[μ] f := by
  filter_upwards [finite_ae hp hf] with x hx
  exact ENNReal.ofReal_toReal hx

theorem realRep_eLpNorm {μ : Measure ℝ} {p : ℝ} (hp : 0<p) {f : ℝ → ℝ≥0∞}
    (hf : Good μ p f) : eLpNorm (realRep f) (ENNReal.ofReal p) μ = lp μ p f := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp.not_ge]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,one_div,lp]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [realRep_ae hp hf] with x hx
  rw [Real.enorm_eq_ofReal (realRep_nonneg f x),hx]

theorem realRep_memLp {μ : Measure ℝ} {p : ℝ} (hp : 0<p) {f : ℝ → ℝ≥0∞}
    (hf : Good μ p f) : MemLp (realRep f) (ENNReal.ofReal p) μ := by
  refine ⟨hf.1.ennreal_toReal.aestronglyMeasurable,?_⟩
  rw [realRep_eLpNorm hp hf]
  exact hf.2.lt_top

theorem conv_congr_ae {f f' k k' : ℝ → ℝ≥0∞}
    (hf : f =ᵐ[volume] f') (hk : k =ᵐ[volume] k') :
    conv k f = conv k' f' := by
  funext v
  unfold conv
  apply lintegral_congr_ae
  filter_upwards [hf,(reflect_preserving v).quasiMeasurePreserving.ae_eq hk] with u hu hk'
  change k (v-u)=k' (v-u) at hk'
  rw [hu,hk']

theorem tri_congr_ae {f f' g g' k k' : ℝ → ℝ≥0∞}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') (hk : k =ᵐ[volume] k') :
    tri k f g = tri k' f' g' := by
  unfold tri
  apply lintegral_congr_ae
  filter_upwards [hg] with v hv
  apply lintegral_congr_ae
  filter_upwards [hf,(reflect_preserving v).quasiMeasurePreserving.ae_eq hk] with u hu hk'
  change k (v-u)=k' (v-u) at hk'
  rw [hu,hv,hk']

-- This formalizes the exact passage between the finite-a.e. ENNReal
-- nonnegative version used here and ordinary real Lebesgue Lp.
theorem real_trilinear_representatives {p q r : ℝ} (hp : 0<p) (hq : 0<q) (hr : 0<r)
    {k f g : ℝ → ℝ≥0∞} (hk : Good volume r k) (hf : Good volume p f) (hg : Good volume q g) :
    tri k f g = tri (fun t => ENNReal.ofReal (realRep k t))
        (fun t => ENNReal.ofReal (realRep f t)) (fun t => ENNReal.ofReal (realRep g t)) :=
  tri_congr_ae (realRep_ae hp hf).symm (realRep_ae hq hg).symm (realRep_ae hr hk).symm

end PV
