import Base
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
namespace Greenspan
noncomputable section
def zpar (t : ℝ) : ℂ := ⟨Real.cos t,Real.sin t⟩
lemma zpar_norm (t : ℝ) : ‖zpar t‖=1 := by
  have hh := Complex.sq_norm (zpar t)
  rw [Complex.normSq_apply] at hh
  change ‖zpar t‖^2 = Real.cos t*Real.cos t+Real.sin t*Real.sin t at hh
  nlinarith [Real.sin_sq_add_cos_sq t,norm_nonneg (zpar t)]
def zunit (t : ℝ) : U := ⟨zpar t,zpar_norm t⟩
lemma zpar_exp (t : ℝ) : zpar t=Complex.exp ((t:ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp only [zpar,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
lemma zunit_surj : Function.Surjective zunit := by
  intro z
  refine ⟨z.val.arg,Subtype.ext ?_⟩
  change zpar z.val.arg=z.val
  rw [zpar_exp]
  have hh := Complex.norm_mul_exp_arg_mul_I z.val
  simpa [z.property] using hh
lemma zunit_period (t s : ℝ) :
    zunit t=zunit s ↔ ∃ n : ℤ, t=s+(n:ℝ)*(2*Real.pi) := by
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    change zpar t=zpar s at hh
    rw [zpar_exp,zpar_exp,Complex.exp_eq_exp_iff_exists_int] at hh
    obtain ⟨n,hn⟩ := hh
    refine ⟨n,?_⟩
    have hi := congrArg Complex.im hn
    simpa [Complex.mul_im,Complex.mul_re] using hi
  · rintro ⟨n,hn⟩
    apply Subtype.ext
    change zpar t=zpar s
    rw [zpar_exp,zpar_exp,Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n,?_⟩
    rw [hn]
    push_cast
    ring
lemma zpar_two_re (t : ℝ) : (zpar t^2).re=Real.cos (2*t) := by
  rw [pow_two,Complex.mul_re,Real.cos_two_mul']
  simp [zpar,pow_two]
lemma zpar_two_im (t : ℝ) : (zpar t^2).im=Real.sin (2*t) := by
  rw [pow_two,Complex.mul_im,Real.sin_two_mul]
  simp [zpar]
  ring
def rpar (b t : ℝ) : ℝ := a b/(1-b*Real.cos (2*t))
def hpar (b t : ℝ) : ℝ := b*Real.sin (2*t)/(1-b*Real.cos (2*t))
def cart (p : Pt) : ℝ × ℝ × ℝ := (p.1.re,p.1.im,p.2)
def param (b t : ℝ) : ℝ × ℝ × ℝ :=
  (rpar b t*Real.cos t,rpar b t*Real.sin t,hpar b t)
lemma param_exact (b t : ℝ) : cart (curve b (zunit t))=param b t := by
  change (((a b / den b (zpar t)) • zpar t).re,
    ((a b / den b (zpar t)) • zpar t).im,
    b * (zpar t^2).im / den b (zpar t)) = param b t
  rw [Complex.smul_re,Complex.smul_im]
  unfold den
  rw [zpar_two_re,zpar_two_im]
  rfl
lemma dpar_pos {b : ℝ} (hb : 0<b) (hb1 : b<1) (t : ℝ) :
    0 < 1-b*Real.cos (2*t) := by
  rw [← zpar_two_re]
  exact denpos hb hb1 (zpar_norm t)
lemma rpar_pos {b : ℝ} (hb : 0<b) (hb1 : b<1) (t : ℝ) :
    0<rpar b t := div_pos (apos hb hb1) (dpar_pos hb hb1 t)
lemma real_cos2_analytic (t : ℝ) : AnalyticAt ℝ (fun x : ℝ => Real.cos (2*x)) t :=
  Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
lemma real_sin2_analytic (t : ℝ) : AnalyticAt ℝ (fun x : ℝ => Real.sin (2*x)) t :=
  Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)
lemma r_analytic {b : ℝ} (hb : 0<b) (hb1 : b<1) (t : ℝ) :
    AnalyticAt ℝ (rpar b) t := by
  unfold rpar
  exact analyticAt_const.div (analyticAt_const.sub
    (analyticAt_const.mul (real_cos2_analytic t))) (dpar_pos hb hb1 t).ne'
lemma h_analytic {b : ℝ} (hb : 0<b) (hb1 : b<1) (t : ℝ) :
    AnalyticAt ℝ (hpar b) t := by
  unfold hpar
  exact (analyticAt_const.mul (real_sin2_analytic t)).div
    (analyticAt_const.sub (analyticAt_const.mul (real_cos2_analytic t))) (dpar_pos hb hb1 t).ne'
lemma param_analytic {b : ℝ} (hb : 0<b) (hb1 : b<1) (t : ℝ) :
    AnalyticAt ℝ (param b) t := by
  unfold param
  exact ((r_analytic hb hb1 t).mul Real.analyticAt_cos).prod
    (((r_analytic hb hb1 t).mul Real.analyticAt_sin).prod (h_analytic hb hb1 t))
lemma param_regular {b : ℝ} (hb : 0<b) (hb1 : b<1) (t : ℝ) :
    deriv (param b) t ≠ 0 := by
  have hr := (r_analytic hb hb1 t).differentiableAt.hasDerivAt
  have hh := (h_analytic hb hb1 t).differentiableAt.hasDerivAt
  have hu := hr.mul (Real.hasDerivAt_cos t)
  have hv := hr.mul (Real.hasDerivAt_sin t)
  have h := hu.prodMk (hv.prodMk hh)
  change HasDerivAt (param b) _ t at h
  rw [h.deriv]
  intro hn
  have hx := congrArg Prod.fst hn
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hn
  change deriv (rpar b) t * Real.cos t + rpar b t * (-Real.sin t)=0 at hx
  change deriv (rpar b) t * Real.sin t + rpar b t * Real.cos t=0 at hy
  have H := congrArg (fun x : ℝ => Real.cos t*x) hy
  have J := congrArg (fun x : ℝ => Real.sin t*x) hx
  have HH := congrArg (fun x : ℝ => rpar b t*x) (Real.sin_sq_add_cos_sq t)
  nlinarith [rpar_pos hb hb1 t]
end
end Greenspan
