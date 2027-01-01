import Smooth
import Boundary
import Mathlib.Analysis.Calculus.Deriv.Inv
namespace Larman
noncomputable section

def lenGrad (x : V) : ℝ := Real.sqrt (dot (grad x) (grad x))
def unitNormal (x : V) : V := (lenGrad x)⁻¹ • grad x
lemma lenGrad_pos {x : V} (hx : F x=1) : 0 < lenGrad x :=
  Real.sqrt_pos.2 (dot_pos (grad_nonzero hx))
lemma normal_unit {x : V} (hx : F x=1) : dot (unitNormal x) (unitNormal x)=1 := by
  have hp := lenGrad_pos hx
  have H : (lenGrad x)^2=dot (grad x) (grad x) := Real.sq_sqrt (dot_nonneg _)
  unfold unitNormal
  rw [dot_smul_left,dot_smul_right,← H]
  field_simp
lemma normal_outward {x : V} (hx : F x=1) : 0 < dot (unitNormal x) x := by
  rw [unitNormal,dot_smul_left,grad_radial]
  have hpos := lenGrad_pos hx
  have H : 0 < 2*(a x+b x)+4*(a x)^2 := by
    unfold F at hx
    nlinarith [sq_nonneg (a x)]
  exact mul_pos (inv_pos.mpr hpos) H
lemma lenGrad_line_deriv {x v : V} (hx : F x=1) :
    DifferentiableAt ℝ (fun t : ℝ => lenGrad (x+t • v)) 0 := by
  have hD : Differentiable ℝ (fun t : ℝ =>
      dot (grad (x+t • v)) (grad (x+t • v))) := by
    unfold dot grad a
    fun_prop
  unfold lenGrad
  apply hD.differentiableAt.sqrt
  simpa using (dot_pos (grad_nonzero hx)).ne'
lemma normal_projection_deriv {x v : V} (hx : F x=1) (htan : dot (grad x) v=0) :
    HasDerivAt (fun t : ℝ => dot (unitNormal (x+t • v)) v) (secondForm x v) 0 := by
  have hN := lenGrad_line_deriv (v:=v) hx
  have hn : lenGrad (x+(0:ℝ) • v) ≠ 0 := by simpa using (lenGrad_pos hx).ne'
  apply resetD ((grad_line_deriv x v 0).div hN.hasDerivAt hn)
  · intro s
    rw [unitNormal,dot_smul_left,div_eq_mul_inv]
    exact mul_comm _ _
  · simp only [zero_smul,add_zero,htan,zero_mul,sub_zero]
    unfold secondForm
    change Hess x v * lenGrad x / (lenGrad x)^2 = Hess x v / lenGrad x
    have H := (lenGrad_pos hx).ne'
    field_simp

theorem positive_normal_deriv {x v : V} (hx : x ∈ frontier K)
    (htan : fderiv ℝ F x v=0) (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ => dot (unitNormal (x+t • v)) v) (secondForm x v) 0 ∧
      0 < secondForm x v := by
  rw [frontier_level] at hx
  change F x=1 at hx
  rw [fderiv_gradient] at htan
  exact ⟨normal_projection_deriv hx htan,secondForm_pos hx hv⟩
end
end Larman
