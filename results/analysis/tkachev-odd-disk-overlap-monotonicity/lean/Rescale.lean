import PolyODE
import Core
import Mathlib.Topology.Order.IntermediateValue
open Polynomial Set Topology
namespace Tk
noncomputable section
/-- First positive zero of the normalized shifted Jacobi polynomial. -/
def FirstRoot (k b : ℕ) (r : ℝ) : Prop :=
  0<r ∧ r<1 ∧ F k b r=0 ∧ ∀ x∈Ioo 0 r,F k b x≠0
lemma F_cont (k b : ℕ) : Continuous (F k b) :=
  continuous_iff_continuousAt.mpr fun x=>(F_deriv k b x).continuousAt
lemma first_pos {k b : ℕ} {r : ℝ} (h : FirstRoot k b r) {x : ℝ} (hx : x∈Ioo 0 r) : 0<F k b x := by
  by_contra hn
  have H := intermediate_value_Icc' hx.1.le (F_cont k b).continuousOn
  obtain ⟨y,hy,e⟩ := H (show (0:ℝ)∈Icc (F k b x) (F k b 0) from ⟨le_of_not_gt hn,by rw [F_zero]; norm_num⟩)
  have hy0 : 0<y := by
    rcases hy.1.eq_or_lt with he|he
    · rw [←he,F_zero] at e; norm_num at e
    · exact he
  exact h.2.2.2 y ⟨hy0,hy.2.trans_lt hx.2⟩ e
def vPoly (k : ℕ) (a : ℝ) : Polynomial ℝ :=
  (1-C a*X^2)*(poly k 1).comp (C a*X^2)
lemma v_eval (k : ℕ) (a s : ℝ) : (vPoly k a).eval s=(1-a*s^2)*F k 1 (a*s^2) := by
  simp [vPoly,F]
lemma v_deriv_eval (k : ℕ) (a s : ℝ) :
    (vPoly k a).derivative.eval s =
      -(2*a*s)*F k 1 (a*s^2)+(1-a*s^2)*(2*a*s)*(poly k 1).derivative.eval (a*s^2) := by
  simp only [vPoly,F,derivative_mul,derivative_sub,derivative_one,derivative_C,derivative_C_mul,
    derivative_X_pow,derivative_comp,eval_add,eval_sub,eval_mul,eval_comp,eval_one,eval_zero,
    eval_C,eval_pow,eval_X,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  ring
lemma v_deriv2_eval (k : ℕ) (a s : ℝ) :
    (vPoly k a).derivative.derivative.eval s =
      -2*a*F k 1 (a*s^2)-8*a^2*s^2*(poly k 1).derivative.eval (a*s^2)+
      (1-a*s^2)*(2*a*(poly k 1).derivative.eval (a*s^2)+
        4*a^2*s^2*(poly k 1).derivative.derivative.eval (a*s^2)) := by
  simp only [vPoly,F,derivative_mul,derivative_sub,derivative_one,derivative_zero,derivative_C,derivative_add,derivative_neg,derivative_C_mul,
    derivative_X_pow,derivative_comp,derivative_X,eval_add,eval_sub,eval_mul,eval_comp,eval_one,
    eval_zero,eval_C,eval_pow,eval_X,Nat.cast_ofNat,Nat.reduceSub,pow_one,pow_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  ring
/-- For odd n=2k+3, c=(n²−1)a, i.e. H−a. -/
def oddC (k : ℕ) (a : ℝ) : ℝ := a*((2*(k:ℝ)+3)^2-1)
lemma v_ode (k : ℕ) (a s : ℝ) (hd : 1-a*s^2≠0) :
    s*(vPoly k a).derivative.derivative.eval s + 3*(vPoly k a).derivative.eval s +
      s*pot a (oddC k a) s*(vPoly k a).eval s=0 := by
  rw [v_deriv2_eval,v_deriv_eval,v_eval]
  have H := F_ode k 1 (a*s^2)
  push_cast at H
  rw [mul_assoc s (pot a (oddC k a) s),←mul_assoc (pot a (oddC k a) s)]
  unfold pot
  rw [div_mul_cancel₀ _ hd]
  unfold oddC
  linear_combination (4*a*s)*H
/-- Build the actual regular solution from a genuine first positive Jacobi root. -/
def solPoly (k : ℕ) (a S : ℝ) (ha : 0<a) (hS : 0<S)
    (h : FirstRoot k 1 (a*S^2)) : Sol a (oddC k a) S where
  v := fun s=>(vPoly k a).eval s
  p := fun s=>(vPoly k a).derivative.eval s
  q := fun s=>(vPoly k a).derivative.derivative.eval s
  hs := hS
  ha := ha.le
  hc := by
    unfold oddC
    have hk : 0≤(k:ℝ) := by positivity
    exact mul_pos ha (by nlinarith [sq_nonneg (k:ℝ)])
  dom := h.2.1
  init := by rw [v_eval]; simp [F_zero]
  root := by rw [v_eval,h.2.2.1,mul_zero]
  pos := by
    intro s hs
    rw [v_eval]
    have hlt : a*s^2<a*S^2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs.2 hs.1.le (by decide)) ha
    exact mul_pos (by linarith [h.2.1]) (first_pos h ⟨mul_pos ha (pow_pos hs.1 2),hlt⟩)
  dv := fun s=>(vPoly k a).hasDerivAt s
  dp := fun s=>(vPoly k a).derivative.hasDerivAt s
  ode := by
    intro s hs
    have hlt : a*s^2<a*S^2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs.2 hs.1.le (by decide)) ha
    exact v_ode k a s (by linarith [h.2.1])
end
end Tk
