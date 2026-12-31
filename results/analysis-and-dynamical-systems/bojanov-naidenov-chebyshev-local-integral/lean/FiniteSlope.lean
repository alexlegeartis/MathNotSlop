import EvalFinite
import BlaschkeEval
import Bernstein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace BN
open Polynomial Set

theorem x0_unit : x0 ∈ Icc (-1:ℝ) 1 := by norm_num [x0]
theorem J_unit (x : ℝ) (hx : x∈Icc x0 x1) : x∈Icc (-1:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := hx
  simp only [x1,x0] at hl hr
  exact ⟨by linarith, by linarith⟩

theorem P11_deriv_lower (x : ℝ) (hx : x∈Icc x0 x1) :
    (16918/1000 : ℝ) ≤ P11.derivative.eval x := by
  let f : ℝ → ℝ := fun x => P11.derivative.eval x
  have hd : ∀ u∈Icc (-1:ℝ) 1, DifferentiableAt ℝ f u :=
    fun u hu => (P11.derivative.hasDerivAt u).differentiableAt
  have hb : ∀ u∈Icc (-1:ℝ) 1, ‖deriv f u‖≤(376384:ℝ) := by
    intro u hu
    change ‖deriv (fun u => P11.derivative.eval u) u‖≤_
    rw [(P11.derivative.hasDerivAt u).deriv,Real.norm_eq_abs]
    exact P11_deriv2_bound u (abs_le.mpr hu)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc _ _)
    x0_unit (J_unit x hx)
  change ‖P11.derivative.eval x - P11.derivative.eval x0‖≤376384*‖x-x0‖ at H
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at H
  have hdiff : |x-x0|≤(1/100000000 : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hr := hx.2
    unfold x1 at hr
    linarith
  have H' := mul_le_mul_of_nonneg_left hdiff (by norm_num : (0:ℝ)≤376384)
  obtain ⟨HL,HR⟩ := abs_le.mp (le_trans H H')
  linarith [P11_deriv_x0]

theorem P11_feasible_degree : P11.natDegree≤11 := P_natDegree_le _ _
theorem P11_feasible_norm (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : |P11.eval x|≤1 :=
  P_norm_le _ _ _ (by norm_num) (by norm_num) (abs_le.mpr hx)

theorem P11_not_T : P11≠T 11 := by
  intro h
  have h' := congrArg (fun p : Polynomial ℝ => p.eval 0) h
  change P11.eval 0 = (T 11).eval 0 at h'
  rw [P11_eval,T_eval_11] at h'
  norm_num at h'

theorem P11_not_negT : P11≠ -T 11 := by
  intro h
  have h' := congrArg (fun p : Polynomial ℝ => p.eval 0) h
  change P11.eval 0 = (-T 11).eval 0 at h'
  rw [P11_eval,eval_neg,T_eval_11] at h'
  norm_num at h'

noncomputable def eta (n k : Nat) : ℝ := Real.cos (((n-k:Nat):ℝ)*Real.pi/n)

theorem eta11_2 : eta 11 2=leftI := by
  unfold eta leftI
  rw [← Real.cos_pi_sub]
  congr 1 <;> norm_num <;> ring

theorem eta11_3 : eta 11 3=rightI := by
  unfold eta rightI
  rw [← Real.cos_pi_sub]
  congr 1 <;> norm_num <;> ring

theorem T_source_identity (n : Nat) (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
    (T n).eval x=Real.cos ((n:ℝ)*Real.arccos x) := by
  have h := T_cos n (Real.arccos x)
  rwa [Real.cos_arccos hx.1 hx.2] at h

#print axioms P11_deriv_lower
#print axioms P11_feasible_norm
#print axioms P11_not_T
#print axioms P11_not_negT
#print axioms eta11_2
#print axioms T_source_identity
end BN
