import Model
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
open Set Filter
open scoped InnerProductSpace Topology
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem firm {f : U E → E} (hf : Selector f) (u v : U E) :
    ‖f u-f v‖^2 ≤ ⟪f u-f v,u.val-v.val⟫_ℝ := by
  let d := f u-f v
  have E1 : d+v.val=f u-f (opp v) := by dsimp [d]; rw [←hf.1 v]; abel
  have E2 : u.val-d=f v-f (opp u) := by dsimp [d]; rw [←hf.1 u]; abel
  have H := hf.2 u (opp v)
  have J := hf.2 v (opp u)
  rw [←E1] at H
  rw [←E2] at J
  have H2 : ‖d+v.val‖^2≤1 := by nlinarith [norm_nonneg (d+v.val)]
  have J2 : ‖u.val-d‖^2≤1 := by nlinarith [norm_nonneg (u.val-d)]
  rw [norm_add_sq_real, v.property] at H2
  rw [norm_sub_sq_real, u.property,real_inner_comm d u.val] at J2
  change ‖d‖^2≤⟪d,u.val-v.val⟫_ℝ
  rw [inner_sub_right]
  linarith
theorem firm_lipschitz {f : U E → E} (hf : Selector f) (u v : U E) :
    ‖f u-f v‖ ≤ ‖u.val-v.val‖ := by
  have H := firm hf u v
  have J := real_inner_le_norm (f u-f v) (u.val-v.val)
  by_contra! h
  have hp : 0<‖f u-f v‖ := lt_of_le_of_lt (norm_nonneg _) h
  nlinarith [mul_lt_mul_of_pos_left h hp]
theorem centered {f : U E → E} (hf : Selector f) (u v : U E) :
    ‖(f u-f v)-(1/2:ℝ)•(u.val-v.val)‖ ≤ (1/2:ℝ)*‖u.val-v.val‖ := by
  have H := firm hf u v
  have J : ‖(f u-f v)-(1/2:ℝ)•(u.val-v.val)‖^2 ≤ ((1/2:ℝ)*‖u.val-v.val‖)^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    nlinarith
  nlinarith [norm_nonneg ((f u-f v)-(1/2:ℝ)•(u.val-v.val)),norm_nonneg (u.val-v.val)]
noncomputable def round (f : U E → E) (θ : ℝ) (u : U E) : E :=
  (1-θ)•f u + (θ/2)•u.val
theorem round_center {f : U E → E} (hf : Selector f) (θ : ℝ) (hθ : θ≤1) (u v : U E) :
    ‖(round f θ u-round f θ v)-(1/2:ℝ)•(u.val-v.val)‖ ≤
      ((1-θ)/2)*‖u.val-v.val‖ := by
  have E : (round f θ u-round f θ v)-(1/2:ℝ)•(u.val-v.val) =
      (1-θ)•((f u-f v)-(1/2:ℝ)•(u.val-v.val)) := by
    unfold round
    simp only [smul_sub, smul_smul]
    module
  rw [E,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hθ)]
  calc
    _ ≤ (1-θ)*((1/2:ℝ)*‖u.val-v.val‖) :=
      mul_le_mul_of_nonneg_left (centered hf u v) (sub_nonneg.mpr hθ)
    _ = _ := by ring
theorem round_inj {f : U E → E} (hf : Selector f) (θ : ℝ) (hp : 0<θ) (hθ : θ≤1) :
    Function.Injective (round f θ) := by
  intro u v hu
  have H := round_center hf θ hθ u v
  rw [hu,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at H
  have h : ‖u.val-v.val‖=0 := by
    by_contra! hn
    have Hn : 0<‖u.val-v.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    nlinarith [mul_pos hp Hn]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h))
theorem ball_selector : Selector (fun u : U E => (1/2:ℝ)•u.val) := by
  refine ⟨?_,?_⟩
  · intro u; change (1/2:ℝ)•u.val-(1/2:ℝ)•(opp u).val=u.val; rw [opp_val,←smul_sub,sub_neg_eq_add,←two_smul ℝ,smul_smul]; norm_num
  · intro u v
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    have H := norm_sub_le u.val v.val
    rw [u.property,v.property] at H
    linarith
theorem round_selector {f : U E → E} (hf : Selector f) (θ : ℝ) (hp : 0≤θ) (hθ : θ≤1) :
    Selector (round f θ) := by
  have diff (u v : U E) : round f θ u-round f θ v =
      (1-θ)•(f u-f v)+(θ/2)•(u.val-v.val) := by unfold round; simp only [smul_sub]; abel
  refine ⟨?_,?_⟩
  · intro u
    rw [diff,hf.1,opp_val,sub_neg_eq_add,←two_smul ℝ,smul_smul,←add_smul]
    ring_nf
    simp
  · intro u v
    rw [diff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hθ),Real.norm_of_nonneg (by positivity)]
    have H := mul_le_mul_of_nonneg_left (hf.2 u v) (sub_nonneg.mpr hθ)
    have J := norm_sub_le u.val v.val
    rw [u.property,v.property] at J
    have K := mul_le_mul_of_nonneg_left J (show 0≤θ/2 by positivity)
    linarith
theorem derivative_center {u x : ℝ→E} {t : ℝ} {a b : E} (hu : HasDerivAt u b t) (hx : HasDerivAt x a t)
    {c : ℝ} (h : ∀ s, ‖(x s-x t)-(1/2:ℝ)•(u s-u t)‖ ≤ c*‖u s-u t‖) :
    ‖a-(1/2:ℝ)•b‖ ≤ c*‖b‖ := by
  have H := (hx.sub (hu.const_smul (1/2:ℝ))).tendsto_slope
  have J := hu.tendsto_slope
  apply le_of_tendsto_of_tendsto H.norm (tendsto_const_nhds.mul J.norm)
  filter_upwards with s
  rw [slope_def_module,slope_def_module]
  simp only [Pi.sub_apply,Pi.smul_apply]
  have E : (x s-(1/2:ℝ)•u s)-(x t-(1/2:ℝ)•u t) =
       (x s-x t)-(1/2:ℝ)•(u s-u t) := by rw [smul_sub]; abel
  rw [E,norm_smul,norm_smul]
  calc
    _ ≤ ‖(s-t)⁻¹‖ * (c*‖u s-u t‖) := mul_le_mul_of_nonneg_left (h s) (norm_nonneg _)
    _ = _ := by ring
theorem derivative_gap {a b : E} (θ : ℝ) (hp : 0<θ) (hθ : θ≤1) (hb : b≠0)
    (h : ‖a-(1/2:ℝ)•b‖ ≤ ((1-θ)/2)*‖b‖) : 0<⟪a,b⟫_ℝ-‖a‖^2 := by
  have H : ‖a-(1/2:ℝ)•b‖^2 ≤ (((1-θ)/2)*‖b‖)^2 := by
    have h' : 0≤((1-θ)/2)*‖b‖ := by positivity
    gcongr
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at H
  have hn : 0<‖b‖ := norm_pos_iff.mpr hb
  have H' : ((1-θ)/2*‖b‖)^2 < ((1/2:ℝ)*‖b‖)^2 := by
    have hp' : 0≤(1-θ)/2*‖b‖ := by positivity
    apply pow_lt_pow_left₀
    · nlinarith [mul_pos hp hn]
    · exact hp'
    · decide
  nlinarith
theorem tangent {f : U E → E} (hf : Selector f) {u : ℝ→U E} {t : ℝ} {a : E}
    (hx : HasDerivAt (fun t => f (u t)) a t) : ⟪(u t).val,a⟫_ℝ=0 := by
  let F : ℝ→ℝ := fun s => ⟪(u t).val, f (u s)⟫_ℝ
  have hD : HasDerivAt F ⟪(u t).val,a⟫_ℝ t := (hasDerivAt_const t (u t).val).inner ℝ hx |>.congr_deriv (by simp)
  have hM : IsLocalMax F t := by
    apply Filter.Eventually.of_forall
    intro s
    exact selector_mem hf (u s) (u t)
  exact hM.hasDerivAt_eq_zero hD
end CW
