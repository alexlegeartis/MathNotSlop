import VirialCalc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory intervalIntegral Set Topology
namespace Tk
noncomputable section
variable {a c S : ℝ} (A : Sol a c S)
lemma weight_mass_pos : 0 < ∫ s in 0..S,weight a A.v s := by
  apply intervalIntegral.integral_pos A.hs A.weight_cont
    (fun s h=>A.weight_nonneg ⟨h.1.le,h.2⟩)
  exact ⟨S/2,⟨by linarith [A.hs],by linarith [A.hs]⟩,
    A.weight_pos ⟨by linarith [A.hs],by linarith [A.hs]⟩⟩
lemma virial_one : 2*c*(∫ s in 0..S, weight a A.v s)=S^4*(A.p S)^2 := by
  have HI : IntervalIntegrable (fun s=>2*c*weight a A.v s) volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le A.hs.le]
    exact continuousOn_const.mul A.weight_cont
  have HD (s : ℝ) (h : s∈Ioo 0 S) :
      HasDerivAt (J1 A) (2*c*weight a A.v s) s := by
    rw [←integrand1_eq A (Ioo_subset_Icc_self h)]
    exact J1_deriv A h
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le A.hs.le (J1_cont A) HD HI
  rw [intervalIntegral.integral_const_mul] at H
  simpa [J1,A.root] using H
lemma virial_three : S^6*(A.p S)^2≤6*c*(∫ s in 0..S,s^2*weight a A.v s) := by
  have Hi : IntervalIntegrable (integrand3 A) volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le A.hs.le]; exact int3_cont A
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le A.hs.le (J3_cont A)
    (fun s h=>J3_deriv A h) Hi
  have E : (∫ s in 0..S,integrand3 A s)=S^6*(A.p S)^2 := by simpa [J3,A.root] using H
  rw [←E,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on A.hs.le Hi
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le A.hs.le]
    exact continuousOn_const.mul ((continuousOn_id.pow 2).mul A.weight_cont)
  · exact fun s hs=>integrand3_le A hs
/-- Weighted second moment bound, without a Bessel comparison or any parameter differentiation. -/
theorem moment : (S^2/3)*(∫ s in 0..S,weight a A.v s) ≤ ∫ s in 0..S,s^2*weight a A.v s := by
  have H := virial_one A
  have J := virial_three A
  refine le_of_mul_le_mul_left ?_ (mul_pos (by norm_num : (0:ℝ)<6) A.hc)
  nlinarith [congrArg (fun x : ℝ=>S^2*x) H]
end
end Tk
