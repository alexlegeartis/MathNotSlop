import LineKernel
import Laplace
import Mathlib.MeasureTheory.Measure.OpenPos
namespace HardyPower
open Filter Topology MeasureTheory Set Real
open scoped ENNReal
noncomputable section

/-- Standard Fourier inversion for integrable f and its integrable transform,
Sababheh (2009), §2 p.2, with equality of L¹ equivalence classes. -/
def InversionInput : Prop := ∀ f:ℝ→ℂ, Integrable f volume → Integrable (FT volume f) volume →
  ∀ᵐ x ∂volume, f x=(2*Real.pi*1:ℂ)⁻¹*FT volume (FT volume f) (-x)

lemma φ_indicator (a:ℝ) :
    φ a=(Ioi (0:ℝ)).indicator (fun t=>((2*π*a:ℝ):ℂ)*(t:ℂ)*Complex.exp (-(a:ℂ)*(t:ℂ))) := by
  funext t
  by_cases ht:0<t
  · rw [φ_pos ht.le,indicator_of_mem (show t∈Ioi (0:ℝ) from ht)]
    push_cast
    rfl
  · rw [φ_neg (le_of_not_gt ht),indicator_of_notMem (show t∉Ioi (0:ℝ) from ht)]

lemma φ_integrable {a:ℝ} (ha:0<a) : Integrable (φ a) volume := by
  rw [φ_indicator]
  apply (integrable_indicator_iff measurableSet_Ioi).2
  have L := (HardySupport.laplace (z:=-(a:ℂ)) (by simp [ha])).1
  have H := L.const_mul ((2*π*a:ℝ):ℂ)
  change Integrable _ (volume.restrict (Ioi (0:ℝ)))
  simpa only [mul_assoc] using H

lemma φ_transform {a:ℝ} (ha:0<a) (ξ:ℝ) :
    FT volume (φ a) ξ=((2*π:ℝ):ℂ)*G a (-ξ) := by
  let z : ℂ := -(a:ℂ)-(ξ:ℂ)*Complex.I
  have hz : z.re<0 := by simp [z,ha]
  have E : (fun t=>φ a t*phase (-ξ) t)=
      (Ioi (0:ℝ)).indicator (fun t=>((2*π*a:ℝ):ℂ)*((t:ℂ)*Complex.exp (z*(t:ℂ)))) := by
    funext t
    by_cases ht:0<t
    · rw [φ_pos ht.le,indicator_of_mem (show t∈Ioi (0:ℝ) from ht)]
      unfold phase z
      push_cast
      rw [show (-(a:ℂ)-(ξ:ℂ)*Complex.I)*(t:ℂ)=-(a:ℂ)*(t:ℂ)+(-(ξ:ℂ)*(t:ℂ))*Complex.I by ring,Complex.exp_add]
      ring
    · rw [φ_neg (le_of_not_gt ht),zero_mul,indicator_of_notMem (show t∉Ioi (0:ℝ) from ht)]
  unfold FT
  rw [E,integral_indicator measurableSet_Ioi,integral_const_mul,(HardySupport.laplace hz).2]
  unfold G z
  push_cast
  have hz' : -(a:ℂ)-(ξ:ℂ)*Complex.I≠0 := by
    intro E
    have H:=congrArg Complex.re E
    simp at H
    linarith
  have hd : (a:ℂ)-(-(ξ:ℂ))*Complex.I≠0 := by simpa using den_ne ha (-ξ)
  rw [show -(a:ℂ)-(ξ:ℂ)*Complex.I = -((a:ℂ)-(-(ξ:ℂ))*Complex.I) by ring,neg_sq]
  ring

lemma φ_transform_integrable {a:ℝ} (ha:0<a) : Integrable (FT volume (φ a)) volume := by
  have H := ((G_integrable ha).comp_mul_left' (by norm_num : (-1:ℝ)≠0)).const_mul ((2*π:ℝ):ℂ)
  apply H.congr
  exact Eventually.of_forall fun x=>by simp [φ_transform ha]

lemma FT_reflect (f:ℝ→ℂ) (ξ:ℝ) :
    FT volume (fun x=>f (-x)) (-ξ)=FT volume f ξ := by
  unfold FT
  have H := Measure.integral_comp_mul_left (fun x=>f x*phase (-ξ) x) (-1)
  have E : |(-1:ℝ)⁻¹|=1:=by norm_num
  rw [E,one_smul] at H
  simp only [neg_one_mul,phase_mul_arg,neg_neg] at H
  simpa only [neg_neg] using H

theorem G_transform (Inv:InversionInput) {a:ℝ} (ha:0<a) (ξ:ℝ) :
    FT volume (G a) ξ=φ a ξ := by
  have E : FT volume (φ a)=(fun x=>((2*π:ℝ):ℂ)*G a (-x)) := funext (φ_transform ha)
  have H := Inv (φ a) (φ_integrable ha) (φ_transform_integrable ha)
  have A : ∀ᵐ x ∂volume, FT volume (G a) x=φ a x := by
    filter_upwards [H] with x hx
    rw [E,FT_smul,FT_reflect] at hx
    rw [hx]
    push_cast
    field_simp [Real.pi_ne_zero]
  exact congrFun (Measure.eq_of_ae_eq A (FT_continuous (G_integrable ha)) (φ_cont a)) ξ
end
end HardyPower
