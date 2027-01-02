import Questions
namespace Qi
open MeasureTheory Set
open scoped ENNReal Topology
lemma cube_original_mom (c t : ℝ) (k : ℕ) :
    mom (fun u=>c+cube u) cubeLaw k t =
      ∫u in (-1:ℝ)..1, (c+cube u)^k * (Real.exp (c+cube u))^t := by
  unfold mom cubeLaw intervalLaw
  rw [←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  apply intervalIntegral.integral_congr
  intro u hu
  change (c+cube u)^k * Real.exp (t*(c+cube u)) = (c+cube u)^k * (Real.exp (c+cube u))^t
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 2 <;> ring
theorem cube_original_formula (c r s : ℝ) (hrs : s≠r) :
    weightedMean (Real.log ∘ (fun u=>Real.exp (c+cube u))) cubeLaw r s =
      ((∫ u in (-1:ℝ)..1,(Real.exp (c+cube u))^s) /
        (∫ u in (-1:ℝ)..1,(Real.exp (c+cube u))^r))^(1/(s-r)) := by
  have E : Real.log ∘ (fun u=>Real.exp (c+cube u)) = fun u=>c+cube u :=
    funext fun _ => Real.log_exp _
  rw [E,mean_formula (cube_shift_full c) cube_ne r s hrs,cube_original_mom,cube_original_mom]
  simp
lemma cube_original_diagonal (c r : ℝ) :
    weightedMean (Real.log ∘ (fun u=>Real.exp (c+cube u))) cubeLaw r r =
      Real.exp ((∫ u in (-1:ℝ)..1,(c+cube u)*(Real.exp (c+cube u))^r) /
        (∫ u in (-1:ℝ)..1,(Real.exp (c+cube u))^r)) := by
  have E : Real.log ∘ (fun u=>Real.exp (c+cube u)) = fun u=>c+cube u :=
    funext fun _ => Real.log_exp _
  rw [E,weightedMean]
  have D : logMean (fun u=>c+cube u) cubeLaw r r = mean (fun u=>c+cube u) cubeLaw r := by
    unfold logMean
    simp only [show ∀ v:ℝ,(1-v)*r+v*r=r from fun v=>by ring]
    simp
  rw [D,mean,rat,cube_original_mom,cube_original_mom]
  simp
lemma cube_analytic (c t : ℝ) : AnalyticAt ℝ (fun u=>Real.exp (c+cube u)) t := by
  unfold cube
  fun_prop
lemma Fn_analytic (c t : ℝ) : AnalyticAt ℝ (QiScalar.Fn c 0) t := by
  unfold QiScalar.Fn
  fun_prop
end Qi
