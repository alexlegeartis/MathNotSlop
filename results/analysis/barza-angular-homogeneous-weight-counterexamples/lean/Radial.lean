import Base
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open MeasureTheory Set Real
open scoped ENNReal
namespace Barza
noncomputable section

lemma scale_ray (G : ℝ → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    (∫⁻ y in Ioi 0, G y) = ∫⁻ t in Ioi 0, G (t*x) * ENNReal.ofReal x := by
  have im : (fun t : ℝ => t*x) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mul_pos ht hx
    · intro hy
      exact ⟨y/x, div_pos hy hx, div_mul_cancel₀ _ hx.ne'⟩
  have eq := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun t => t*x) (f' := fun _ => x) (s := Ioi 0) measurableSet_Ioi
    (fun t _ => by simpa using ((hasDerivAt_id' t).mul_const x).hasDerivWithinAt (s := Ioi 0))
    (fun _ _ _ _ e => mul_right_cancel₀ hx.ne' e) G
  rw [im, abs_of_pos hx] at eq
  simpa only [mul_comm (ENNReal.ofReal x)] using eq

theorem quadrant_radial (F : Point → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ z in Q, F z) = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x in Ioi (0:ℝ),
      F (x,t*x) * ENNReal.ofReal x := by
  change (∫⁻ z in Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), F z ∂(volume.prod volume)) = _
  rw [setLIntegral_prod F hf.aemeasurable]
  refine Eq.trans ?_ (lintegral_lintegral_swap
    (f := fun x t : ℝ => F (x,t*x) * ENNReal.ofReal x)
    (μ := volume.restrict (Ioi 0)) (ν := volume.restrict (Ioi 0)) ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact scale_ray (fun y => F (x,y)) hx
  · exact ((hf.comp (measurable_fst.prodMk (measurable_snd.mul measurable_fst))).mul
      measurable_fst.ennreal_ofReal).aemeasurable

theorem ray_power (G : ℝ → ℝ≥0∞) {p : ℝ} (hp : p ≠ 0) :
    (∫⁻ t in Ioi 0, G t) = ∫⁻ z in Ioi (0:ℝ),
      G (z^p) * ENNReal.ofReal (|p| * z^(p-1)) := by
  have hinj : InjOn (fun z : ℝ => z^p) (Ioi 0) :=
    (Real.rpow_left_injOn hp).mono (Ioi_subset_Ici_self)
  have im : (fun z : ℝ => z^p) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact Real.rpow_pos_of_pos hz _
    · intro ht
      refine ⟨t ^ p⁻¹, Real.rpow_pos_of_pos ht _, ?_⟩
      change (t ^ p⁻¹)^p=t
      rw [← Real.rpow_mul (mem_Ioi.mp ht).le, inv_mul_cancel₀ hp, Real.rpow_one]
  have eq := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun z hz => (Real.hasDerivAt_rpow_const (p := p)
      (Or.inl (mem_Ioi.mp hz).ne')).hasDerivWithinAt) hinj G
  rw [im] at eq
  refine eq.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hz).le _), mul_comm]

lemma ray_inverse (G : ℝ → ℝ≥0∞) {b : ℝ} (hb : 0 < b) :
    (∫⁻ t in Ioi 0, G t) = ∫⁻ z in Ioi (0:ℝ),
      G (z^(-1/b)) * ENNReal.ofReal ((1/b)*z^(-1/b-1)) := by
  have e : |(-1:ℝ)/b| = 1/b := by rw [abs_div, abs_neg, abs_one, abs_of_pos hb]
  simpa only [e] using ray_power G (p := -1/b) (div_ne_zero (by norm_num) hb.ne')
end
end Barza
