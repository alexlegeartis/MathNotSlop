import Shape
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace NP
theorem scale_F (K : Set V) {s : ℝ} (hs : 0 < s) :
    Fsurf (dilate s K) = s * Fsurf K := by
  let e : V ≃ₜ V :=
    { toFun := fun x => s • x
      invFun := fun x => s⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hs.ne' x
      right_inv := fun x => smul_inv_smul₀ hs.ne' x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c : ℝ≥0∞ := ↑(‖s‖₊ ^ (2:ℝ))
  have hm : area (dilate s K) = c • Measure.map e (area K) := by
    ext1 T hT
    have he : T ∩ frontier (dilate s K) = e '' (e ⁻¹' T ∩ frontier K) := by
      change T ∩ frontier (e '' K) = _
      rw [← e.image_frontier]
      ext x
      constructor
      · rintro ⟨hx,y,hy,rfl⟩
        exact ⟨y,⟨hx,hy⟩,rfl⟩
      · rintro ⟨y,⟨hy,hz⟩,rfl⟩
        exact ⟨hy,y,hz,rfl⟩
    rw [Measure.smul_apply, Measure.map_apply e.continuous.measurable hT]
    unfold area
    rw [Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hT,
      Measure.restrict_apply (e.continuous.measurable hT), he]
    have hscale := Measure.hausdorffMeasure_smul₀ (show (0:ℝ) ≤ 2 by norm_num)
      hs.ne' (e ⁻¹' T ∩ frontier K)
    rw [← Set.image_smul] at hscale
    change (Measure.hausdorffMeasure 2 : Measure V) (e '' (e ⁻¹' T ∩ frontier K)) =
      (‖s‖₊ ^ (2:ℝ)) • _ at hscale
    rw [hscale]
    simp [c, ENNReal.smul_def, mul_left_comm, mul_comm, mul_assoc]
  have hc : c.toReal = s^2 := by
    simp [c, NNReal.rpow_two, Real.norm_eq_abs, sq_abs]
  have hw : Measurable weight := measurable_id.norm.inv
  have hw' : (fun x => weight (e x)) = fun x => s⁻¹ * weight x := by
    funext x
    change ‖s • x‖⁻¹ = s⁻¹ * ‖x‖⁻¹
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_inv_rev, mul_comm]
  rw [Fsurf_eq, Fsurf_eq, hm, integral_smul_measure, hc,
    integral_map e.continuous.measurable.aemeasurable hw.aestronglyMeasurable,
    hw', integral_const_mul, smul_eq_mul]
  field_simp
end NP
