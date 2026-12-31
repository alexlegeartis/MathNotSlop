import Source
import Mathlib.Analysis.SpecialFunctions.Sqrt
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

theorem asinh_derivative (x:ℝ) : HasDerivAt asinhFormula (1/Real.sqrt (x^2+1)) x := by
  let a := Real.sqrt (x^2+1)
  have ha : 0<a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a^2=x^2+1 := Real.sq_sqrt (by positivity)
  have hp : 0<x+a := by
    by_contra! h
    have H := mul_nonneg (show 0≤a-x by linarith) (show 0≤ -x-a by linarith)
    nlinarith
  have H := (Real.hasDerivAt_sqrt (show x^2+1≠0 by positivity)).comp x
    (((hasDerivAt_id x).pow 2).add_const 1)
  have HS : HasDerivAt (fun y:ℝ=>Real.sqrt (y^2+1)) (x/a) x := by
    convert H using 1 <;> try rfl
    change x/a=(1/(2*a))*(2*x^1*1)
    field_simp [ha.ne']
    <;> ring
  have HL := ((hasDerivAt_id x).add HS).log hp.ne'
  convert HL using 1 <;> try rfl
  change 1/a=(1+x/a)/(x+a)
  field_simp [ha.ne',hp.ne']
  <;> ring

def vx (x:ℝ) : ℝ := (1-x)/Real.sqrt (2*x)
def vgen (x:ℝ) : ℝ := -Real.sqrt 2*asinhFormula (vx x)

theorem vgen_eq {x:ℝ} (hx:0<x) : (x-1)/V x 1=vgen x := by
  unfold V vgen vx
  by_cases he:x=1
  · subst x
    norm_num [asinhFormula]
  · rw [if_neg he,mul_one,div_div_eq_mul_div]
    field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr (Ne.symm he)]
    <;> ring

theorem vx_derivative {x:ℝ} (hx:0<x) :
    HasDerivAt vx (-(x+1)/(2*x*Real.sqrt (2*x))) x := by
  let a := Real.sqrt (2*x)
  have ha : 0<a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a^2=2*x := Real.sq_sqrt (by positivity)
  have HS := (Real.hasDerivAt_sqrt (show 2*x≠0 by positivity)).comp x ((hasDerivAt_id x).const_mul 2)
  have hS : HasDerivAt (fun y:ℝ=>Real.sqrt (2*y)) (1/a) x := by
    convert HS using 1 <;> try rfl
    change 1/a=(1/(2*a))*(2*1)
    field_simp [ha.ne']
  have H := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).div hS ha.ne'
  convert H using 1 <;> try rfl
  change -(x+1)/(2*x*a)=((0-1)*a-(1-x)*(1/a))/a^2
  field_simp [ha.ne',hx.ne']
  linear_combination (x-1)*ha2

theorem vgen_derivative {x:ℝ} (hx:0<x) :
    HasDerivAt vgen (Real.sqrt 2*(x+1)/(2*x*Real.sqrt (2*x)*Real.sqrt ((vx x)^2+1))) x := by
  have H := ((asinh_derivative (vx x)).comp x (vx_derivative hx)).const_mul (-Real.sqrt 2)
  convert H using 1 <;> try rfl
  change Real.sqrt 2*(x+1)/(2*x*Real.sqrt (2*x)*Real.sqrt ((vx x)^2+1)) =
    -Real.sqrt 2*(1/Real.sqrt ((vx x)^2+1)* (-(x+1)/(2*x*Real.sqrt (2*x))))
  ring

theorem vreg_expr (t:ℝ) :
    reg V t=Real.sqrt 2*(Real.exp t+1)/(2*Real.sqrt (2*Real.exp t)*Real.sqrt ((vx (Real.exp t))^2+1)) := by
  let x := Real.exp t
  have hx : 0<x := Real.exp_pos _
  have H := vgen_derivative hx
  have Hd : HasDerivAt (fun y:ℝ=>(y-1)/V y 1)
      (Real.sqrt 2*(x+1)/(2*x*Real.sqrt (2*x)*Real.sqrt ((vx x)^2+1))) x := by
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact vgen_eq hy
  unfold reg
  change x*deriv (fun y:ℝ=>(y-1)/V y 1) x=_
  rw [Hd.deriv]
  change x*(Real.sqrt 2*(x+1)/(2*x*Real.sqrt (2*x)*Real.sqrt ((vx x)^2+1)))=Real.sqrt 2*(x+1)/(2*Real.sqrt (2*x)*Real.sqrt ((vx x)^2+1))
  field_simp [hx.ne',show Real.sqrt (2*x)≠0 by positivity,
    show Real.sqrt ((vx x)^2+1)≠0 by positivity]
  <;> ring

theorem vx_sq_add_one {x:ℝ} (hx:0<x) : (vx x)^2+1=(x^2+1)/(2*x) := by
  unfold vx
  rw [div_pow,Real.sq_sqrt (by positivity : 0≤2*x)]
  field_simp [hx.ne']
  <;> ring

theorem V_reg_direct (t:ℝ) : reg V t=FV t := by
  rw [vreg_expr]
  let x := Real.exp t
  have hx : 0<x := Real.exp_pos _
  let a := Real.sqrt (2*x)
  let b := Real.sqrt ((vx x)^2+1)
  have ha : 0<a := Real.sqrt_pos.2 (by positivity)
  have hb : 0<b := Real.sqrt_pos.2 (by positivity)
  have ha2 : a^2=2*x := Real.sq_sqrt (by positivity)
  have hb2 : b^2=(x^2+1)/(2*x) := by
    dsimp [b]
    rw [Real.sq_sqrt (by positivity),vx_sq_add_one hx]
  have h2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hc : C t=(x+x⁻¹)/2 := by rw [Real.cosh_eq,Real.exp_neg]
  have hFV : (FV t)^2=(C t+1)/(2*C t) := Real.sq_sqrt (by positivity [Cpos t])
  have hs : (Real.sqrt 2*(x+1)/(2*a*b))^2=(FV t)^2 := by
    rw [div_pow,mul_pow,h2,mul_pow,mul_pow,ha2,hb2,hFV,hc]
    field_simp [hx.ne',show x^2+1≠0 by positivity]
    <;> ring
  have hp : 0<Real.sqrt 2*(x+1)/(2*a*b) := by positivity
  have hF : 0<FV t := by unfold FV; exact Real.sqrt_pos.2 (by positivity [Cpos t])
  change Real.sqrt 2*(x+1)/(2*a*b)=FV t
  nlinarith
end Raissouli
