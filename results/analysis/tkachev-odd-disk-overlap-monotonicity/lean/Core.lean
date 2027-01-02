import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
open Set Topology
namespace Tk
noncomputable section
def pot (a c s : ℝ) : ℝ := c/(1-a*s^2)
def weight (a : ℝ) (v : ℝ→ℝ) (s : ℝ) : ℝ := s^3*(v s)^2/(1-a*s^2)^2
/-- Regular rescaled solution on its first-zero interval. The parameter c is H−a.
The derivative fields are actual derivatives, not merely formal symbols. -/
structure Sol (a c S : ℝ) where
  v : ℝ→ℝ
  p : ℝ→ℝ
  q : ℝ→ℝ
  hs : 0<S
  ha : 0≤a
  hc : 0<c
  dom : a*S^2<1
  init : v 0=1
  root : v S=0
  pos : ∀ s∈Ioo 0 S,0<v s
  dv : ∀ s, HasDerivAt v (p s) s
  dp : ∀ s, HasDerivAt p (q s) s
  ode : ∀ s∈Ioo 0 S,s*q s+3*p s+s*pot a c s*v s=0
variable {a c S : ℝ}
lemma pot_deriv (s : ℝ) (h : 1-a*s^2≠0) :
    HasDerivAt (pot a c) (2*a*c*s/(1-a*s^2)^2) s := by
  have d := (hasDerivAt_const s (1:ℝ)).sub (((hasDerivAt_id s).pow 2).const_mul a)
  convert! (hasDerivAt_const s c).div d h using 1 <;> try rfl
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_mul,zero_sub,sub_neg_eq_add,zero_add]
  congr 1 <;> ring
namespace Sol
variable (A : Sol a c S)
include A
lemma cv : Continuous A.v := continuous_iff_continuousAt.mpr fun s=>(A.dv s).continuousAt
lemma cp : Continuous A.p := continuous_iff_continuousAt.mpr fun s=>(A.dp s).continuousAt
lemma den_pos {s : ℝ} (h : s∈Icc 0 S) : 0<1-a*s^2 := by
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 2) A.ha
  linarith [A.dom]
lemma v_nonneg {s : ℝ} (h : s∈Icc 0 S) : 0≤A.v s := by
  rcases h.1.eq_or_lt with h0|h0
  · rw [←h0,A.init]; norm_num
  rcases h.2.eq_or_lt with hS|hS
  · rw [hS,A.root]
  exact (A.pos s ⟨h0,hS⟩).le
lemma pot_pos {s : ℝ} (h : s∈Icc 0 S) : 0<pot a c s := div_pos A.hc (A.den_pos h)
lemma pot_cont : ContinuousOn (pot a c) (Icc 0 S) :=
  continuousOn_const.div (by fun_prop) (fun s hs=>(A.den_pos hs).ne')
lemma weight_cont : ContinuousOn (weight a A.v) (Icc 0 S) := by
  unfold weight
  exact ((continuousOn_id.pow 3).mul (A.cv.continuousOn.pow 2)).div (by fun_prop)
    (fun s hs=>pow_ne_zero _ (A.den_pos hs).ne')
lemma weight_nonneg {s : ℝ} (h : s∈Icc 0 S) : 0≤weight a A.v s := by
  unfold weight
  exact div_nonneg (mul_nonneg (pow_nonneg h.1 _) (sq_nonneg _)) (sq_nonneg _)
lemma weight_pos {s : ℝ} (h : s∈Ioo 0 S) : 0<weight a A.v s := by
  unfold weight
  exact div_pos (mul_pos (pow_pos h.1 _) (pow_pos (A.pos s h) _)) (pow_pos (A.den_pos ⟨h.1.le,h.2.le⟩) _)
lemma flux_deriv {s : ℝ} (h : s∈Ioo 0 S) :
    HasDerivAt (fun x=>x^3*A.p x) (-s^3*pot a c s*A.v s) s := by
  have H := (((hasDerivAt_id s).pow 3).mul (A.dp s))
  convert! H using 1 <;> try rfl
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub]
  linear_combination -(s^2)*(A.ode s h)
lemma p_neg {s : ℝ} (h : 0<s) (hS : s≤S) : A.p s<0 := by
  have H : StrictAntiOn (fun x : ℝ=>x^3*A.p x) (Icc 0 S) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 S)
    · exact ((continuous_id.pow 3).mul A.cp).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(A.flux_deriv ht).deriv]
      have hp := A.pot_pos (Ioo_subset_Icc_self ht)
      have hv := A.pos t ht
      nlinarith [mul_pos (mul_pos (pow_pos ht.1 3) hp) hv]
  have E := H (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,A.hs.le⟩) ⟨h.le,hS⟩ h
  simp at E
  exact neg_of_mul_neg_right E (pow_nonneg h.le _)
end Sol
end
end Tk
