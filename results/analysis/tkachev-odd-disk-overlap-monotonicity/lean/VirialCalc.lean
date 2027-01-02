import Core
open Set Topology
namespace Tk
noncomputable section
def potSlope (a c s : ℝ) : ℝ := 2*a*c*s/(1-a*s^2)^2
lemma pot_balance {a c s : ℝ} (h : 1-a*s^2≠0) :
    2*pot a c s+s*potSlope a c s=2*c/(1-a*s^2)^2 := by
  unfold pot potSlope
  field_simp
  ring
variable {a c S : ℝ} (A : Sol a c S)
include A
def J1 (s : ℝ) : ℝ :=
  s^4*(A.p s)^2+2*s^3*A.v s*A.p s+s^4*pot a c s*(A.v s)^2
def J3 (s : ℝ) : ℝ :=
  s^6*(A.p s)^2+s^6*pot a c s*(A.v s)^2
def integrand1 (s : ℝ) : ℝ := s^3*(2*pot a c s+s*potSlope a c s)*(A.v s)^2
def integrand3 (s : ℝ) : ℝ := s^5*(6*pot a c s+s*potSlope a c s)*(A.v s)^2
lemma J1_deriv {s : ℝ} (h : s∈Ioo 0 S) : HasDerivAt (J1 A) (integrand1 A s) s := by
  have d := hasDerivAt_id s
  have hv := A.dv s
  have hp := A.dp s
  have hV : HasDerivAt (pot a c) (potSlope a c s) s :=
    pot_deriv s (A.den_pos (Ioo_subset_Icc_self h)).ne'
  have H := (((d.pow 4).mul (hp.pow 2)).add
    ((((d.pow 3).const_mul 2).mul hv).mul hp)).add (((d.pow 4).mul hV).mul (hv.pow 2))
  convert! H using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  unfold integrand1
  linear_combination -(2*s^3*A.p s+2*s^2*A.v s)*(A.ode s h)
lemma J3_deriv {s : ℝ} (h : s∈Ioo 0 S) : HasDerivAt (J3 A) (integrand3 A s) s := by
  have d := hasDerivAt_id s
  have hv := A.dv s
  have hp := A.dp s
  have hV : HasDerivAt (pot a c) (potSlope a c s) s :=
    pot_deriv s (A.den_pos (Ioo_subset_Icc_self h)).ne'
  have H := ((d.pow 6).mul (hp.pow 2)).add (((d.pow 6).mul hV).mul (hv.pow 2))
  convert! H using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  unfold integrand3
  linear_combination -(2*s^5*A.p s)*(A.ode s h)
lemma integrand1_eq {s : ℝ} (h : s∈Icc 0 S) :
    integrand1 A s=2*c*weight a A.v s := by
  unfold integrand1 weight
  rw [pot_balance (A.den_pos h).ne']
  ring
lemma integrand3_le {s : ℝ} (h : s∈Icc 0 S) :
    integrand3 A s≤6*c*(s^2*weight a A.v s) := by
  have h0 := h.1
  have ha := A.ha
  have hc := A.hc
  have hs : 0≤potSlope a c s := by unfold potSlope; positivity
  have hP := pot_balance (a:=a) (c:=c) (s:=s) (A.den_pos h).ne'
  have E : 6*c/(1-a*s^2)^2 - (6*pot a c s+s*potSlope a c s)=2*s*potSlope a c s := by
    linear_combination -3*hP
  have H : 0≤2*s*potSlope a c s*(s^5*(A.v s)^2) := by positivity
  unfold integrand3 weight
  have he : 6*c*(s^2*(s^3*(A.v s)^2/(1-a*s^2)^2)) -
    s^5*(6*pot a c s+s*potSlope a c s)*(A.v s)^2 = 2*s*potSlope a c s*(s^5*(A.v s)^2) := by
    linear_combination (s^5*(A.v s)^2)*E
  linarith
lemma J1_cont : ContinuousOn (J1 A) (Icc 0 S) := by
  unfold J1
  exact (((continuousOn_id.pow 4).mul (A.cp.continuousOn.pow 2)).add
    (((continuousOn_const.mul (continuousOn_id.pow 3)).mul A.cv.continuousOn).mul A.cp.continuousOn)).add
    (((continuousOn_id.pow 4).mul A.pot_cont).mul (A.cv.continuousOn.pow 2))
lemma J3_cont : ContinuousOn (J3 A) (Icc 0 S) := by
  unfold J3
  exact ((continuousOn_id.pow 6).mul (A.cp.continuousOn.pow 2)).add
    (((continuousOn_id.pow 6).mul A.pot_cont).mul (A.cv.continuousOn.pow 2))
lemma slope_cont : ContinuousOn (potSlope a c) (Icc 0 S) := by
  unfold potSlope
  exact (by fun_prop : ContinuousOn (fun s : ℝ=>2*a*c*s) _).div (by fun_prop)
    (fun s h=>pow_ne_zero _ (A.den_pos h).ne')
lemma int3_cont : ContinuousOn (integrand3 A) (Icc 0 S) := by
  unfold integrand3
  exact ((continuousOn_id.pow 5).mul ((continuousOn_const.mul A.pot_cont).add
    (continuousOn_id.mul (slope_cont A)))).mul (A.cv.continuousOn.pow 2)
end
end Tk
