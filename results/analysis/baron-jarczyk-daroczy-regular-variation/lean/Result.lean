import MonotoneSol
import Necessary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Filter Set Topology MeasureTheory
namespace Dar
noncomputable section
lemma regular_cont {f : ℝ→ℝ} (h : ContinuousOn f (Ioi 0)) : Regular f := by
  left
  intro U hU
  have H := h.isOpen_inter_preimage isOpen_Ioi hU
  rw [inter_comm]
  exact H.measurableSet.nullMeasurableSet
/-- The witness is the same function for all parts of the construction and optional smoothness. -/
theorem full_family (ψ : ℝ→ℝ) (hp : Function.Periodic ψ 1) (hc : Continuous ψ) (hpos : ∀ s,0<ψ s) :
    ∃ f : ℝ→ℝ, Positive f ∧ Regular f ∧ ContinuousOn f (Ioi 0) ∧ Equation f ∧ RV f (-1) ∧
      Tendsto (fun x=>x*f x-ψ (Real.log (Real.log x)/Real.log 2)) atTop (𝓝 0) ∧
      ((∃ s t,ψ s≠ψ t)→¬∃ c : ℝ,∀ x>0,f x=c/x) ∧
      (ContDiff ℝ 1 ψ → ∀ x y : ℝ,0<x→x<y→f y<f x) := by
  obtain ⟨B,m,hm0,hm,hb⟩ := profile_bounds hp hc hpos
  have hcont := sol_cont hp hc hb
  refine ⟨sol ψ,fun x hx=>div_pos (hm0.trans_le (factor_lower hp hc hb hm x hx)) hx,
    regular_cont hcont,hcont,sol_equation hp hc hb,sol_rv hp hc hb hm0 hm,?_,sol_nonreciprocal hp hc hb,
    fun h=>construction_strict ψ hp h hpos⟩
  refine (factor_profile hp hc hb).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  unfold seed sol
  rw [phase_eq hx]
  have hx0 : x≠0 := by linarith
  field_simp
/-- Concrete nonconstant smooth period-one profile. -/
def exampleProfile (s : ℝ) := 2+Real.cos (2*Real.pi*s)
lemma example_period : Function.Periodic exampleProfile 1 := by
  intro s
  unfold exampleProfile
  rw [show 2*Real.pi*(s+1)=2*Real.pi*s+2*Real.pi by ring,Real.cos_add_two_pi]
lemma example_pos (s : ℝ) : 0<exampleProfile s := by unfold exampleProfile; linarith [Real.neg_one_le_cos (2*Real.pi*s)]
lemma example_smooth : ContDiff ℝ 1 exampleProfile := by unfold exampleProfile; fun_prop
lemma example_nonconst : ∃ s t,exampleProfile s≠exampleProfile t := by
  refine ⟨0,1/2,?_⟩
  unfold exampleProfile
  rw [mul_zero,Real.cos_zero,show 2*Real.pi*(1/2)=Real.pi by ring,Real.cos_pi]
  norm_num
/-- The literal uniqueness question answered negatively with an explicit positive continuous
strictly decreasing, regularly varying (hence measurable) nonreciprocal solution. -/
theorem uniqueness_false :
    ∃ f : ℝ→ℝ, Positive f ∧ Regular f ∧ ContinuousOn f (Ioi 0) ∧ Equation f ∧ RV f (-1) ∧
      (∀ x y : ℝ,0<x→x<y→f y<f x) ∧ ¬∃ c : ℝ,∀ x>0,f x=c/x := by
  obtain ⟨f,hp,hr,hc,he,hv,ht,hn,hs⟩ :=
    full_family exampleProfile example_period example_smooth.continuous example_pos
  exact ⟨f,hp,hr,hc,he,hv,hs example_smooth,hn example_nonconst⟩
lemma reciprocal_equation (c : ℝ) : Equation (fun x=>c/x) := by
  intro x hx
  have hx1 : 0<x+1 := by linarith
  field_simp [hx.ne',hx1.ne']
  <;> ring
lemma slow_factor {f : ℝ→ℝ} (hf : Positive f) (hr : RV f (-1)) :
    RV (fun x=>x*f x) 0 := by
  intro c hc
  have H := (hr c hc).const_mul c
  rw [Real.rpow_neg_one,mul_inv_cancel₀ hc.ne'] at H
  rw [Real.rpow_zero]
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp [hx.ne',(hf x hx).ne']
  <;> ring
/-- The factor x*f(x) is indeed slowly varying, and its square-ratio tends to one. -/
theorem necessity_full (U : UniformInput) (P : PotterInput) {f : ℝ→ℝ} {ρ : ℝ}
    (hf : Positive f) (hr : Regular f) (hv : RV f ρ) (he : Equation f) :
    ρ=-1 ∧ RV (fun x=>x*f x) 0 ∧ Tendsto (fun x=>(x^2*f (x^2))/(x*f x)) atTop (𝓝 1) := by
  obtain ⟨hρ,h⟩ := necessary U P hf hr hv he
  rw [hρ] at hv
  exact ⟨hρ,slow_factor hf hv,h⟩

end
end Dar
