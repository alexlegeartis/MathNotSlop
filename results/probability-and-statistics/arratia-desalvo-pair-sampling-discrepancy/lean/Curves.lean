import RaceModel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators Topology
namespace PairSampling

def finiteA (n:ℕ) (u:ℝ) : ℝ := if 0<u then Real.exp (-(n:ℝ)*u)*(1+u)^n else 1
def dustA (u:ℝ) : ℝ := if 0<u then Real.exp (-u^2/2) else 1
lemma finiteA_meas (n:ℕ) : Measurable (finiteA n) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
lemma dustA_meas : Measurable dustA := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
lemma finiteA_bounds (n:ℕ) (t:ℝ) : 0≤finiteA n t ∧ finiteA n t≤1 := by
  unfold finiteA; split_ifs with ht
  · constructor
    · positivity
    · have hp : (1+t)^n≤(Real.exp t)^n:=pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) _ -- adjusted below
      have H:=mul_le_mul_of_nonneg_left hp (Real.exp_pos (-(n:ℝ)*t)).le
      rw [←Real.exp_nat_mul,←Real.exp_add] at H
      simpa [show -(n:ℝ)*t+(n:ℝ)*t=0 by ring] using H
  · simp
lemma dustA_bounds (t:ℝ) : 0≤dustA t ∧ dustA t≤1 := by
  unfold dustA; split_ifs
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])⟩
  · simp
lemma equalSurv_scale (n:ℕ) {a:ℝ} (ha:0<a) (hn:0<n) (t:ℝ) :
    equalSurv n a t=finiteA n (Real.sqrt (a/n)*t) := by
  let s:=Real.sqrt (a/n)
  have hs:0<s:=Real.sqrt_pos.mpr (by positivity)
  unfold equalSurv finiteA; change (if 0<t then Real.exp (-(n:ℝ)*loss t (a/n)) else 1)=if 0<s*t then Real.exp (-(n:ℝ)*(s*t))*(1+s*t)^n else 1
  by_cases ht:0<t
  · rw [if_pos ht,if_pos (mul_pos hs ht)]
    have he:-(n:ℝ)*loss t (a/n)=(n:ℝ)*(-loss t (a/n)):=by ring
    rw [he,Real.exp_nat_mul,loss_exp ht (by positivity),gammaSurv,mul_pow,←Real.exp_nat_mul]
    change Real.exp ((n:ℝ)*(-s*t))*(1+s*t)^n=_
    ring_nf
  · rw [if_neg ht,if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt ht)))]
lemma dustSurv_scale {a:ℝ} (ha:0<a) (t:ℝ) : dustSurv a t=dustA (Real.sqrt a*t) := by
  unfold dustSurv dustA; by_cases ht:0<t
  · rw [if_pos ht,if_pos (mul_pos (Real.sqrt_pos.mpr ha) ht),mul_pow,Real.sq_sqrt ha.le]; ring_nf
  · rw [if_neg ht,if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_not_gt ht)))]

-- Change scale in the exact density integral, valid for any bounded
-- measurable test function (not just one candidate family).
lemma gamma_expect_scaled {r s c:ℝ} (hs:0<s) (he:r=s*c) {U:TimeLaw} (hU:GammaSpec r U)
    {f:ℝ→ℝ} (hf:Measurable f) (hb:∀t,0≤f t ∧ f t≤1) :
    expectation U (fun t=>f (s*t))=∫ t in Ioi (0:ℝ), f t*(c^2*t*Real.exp (-c*t)) := by
  rw [hU.2 (fun t:ℝ=>f (s*t)) (hf.comp (measurable_const.mul measurable_id)) (fun t=>hb (s*t))]
  let g:=fun t:ℝ=>f t*(c^2*t*Real.exp (-c*t))
  have H := integral_comp_mul_left_Ioi' g 0 hs
  simp only [mul_zero,smul_eq_mul] at H
  rw [←H,←integral_const_mul]
  apply integral_congr_ae; exact Eventually.of_forall (fun t=>by unfold g; rw [he]; ring_nf)

def finiteWin (n:ℕ) (r:ℝ) : ℝ := ∫ t in Ioi (0:ℝ), (r^2*t)*Real.exp (-(n+r)*t)*(1+t)^n
def dustWin (c:ℝ) : ℝ := ∫ t in Ioi (0:ℝ), (c^2*t)*Real.exp (-c*t-t^2/2)
def finiteRaw (n:ℕ) (r:ℝ) : ℝ := r^2/(r^2+n)-finiteWin n r
def dustRaw (c:ℝ) : ℝ := c^2/(1+c^2)-dustWin c
lemma finiteWin_scale {a b:ℝ} (ha:0<a) (hb:0<b) {n:ℕ} (hn:0<n) {U:TimeLaw}
    (hU:GammaSpec (Real.sqrt b) U) : expectation U (equalSurv n a)=finiteWin n (Real.sqrt b/Real.sqrt (a/n)) := by
  let s:=Real.sqrt (a/n)
  have hs:0<s:=Real.sqrt_pos.mpr (by positivity)
  rw [show equalSurv n a=(fun t=>finiteA n (s*t)) from funext (equalSurv_scale n ha hn)]
  rw [gamma_expect_scaled hs (by field_simp [hs.ne'] : Real.sqrt b=s*(Real.sqrt b/s)) hU (finiteA_meas n) (finiteA_bounds n)]
  unfold finiteWin
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  unfold finiteA; rw [if_pos ht]
  have H : -(n+Real.sqrt b/s)*t= -(n:ℝ)*t+-(Real.sqrt b/s)*t:=by ring
  change _=(Real.sqrt b/s)^2*t*Real.exp (-(n+Real.sqrt b/s)*t)*(1+t)^n
  rw [H,Real.exp_add]; ring_nf
lemma dustWin_scale {a b:ℝ} (ha:0<a) (hb:0<b) {U:TimeLaw}
    (hU:GammaSpec (Real.sqrt b) U) : expectation U (dustSurv a)=dustWin (Real.sqrt b/Real.sqrt a) := by
  let s:=Real.sqrt a
  have hs:0<s:=Real.sqrt_pos.mpr ha
  rw [show dustSurv a=(fun t=>dustA (s*t)) from funext (dustSurv_scale ha)]
  rw [gamma_expect_scaled hs (by field_simp [hs.ne'] : Real.sqrt b=s*(Real.sqrt b/s)) hU dustA_meas dustA_bounds]
  unfold dustWin
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  unfold dustA; rw [if_pos ht,sub_eq_add_neg,Real.exp_add]; dsimp [s]; ring_nf

lemma finite_mass_formula {a b:ℝ} (ha:0<a) (hb:0<b) (hab:a+b=1) {n:ℕ} (hn:0<n) :
    (Real.sqrt b/Real.sqrt (a/n))^2/((Real.sqrt b/Real.sqrt (a/n))^2+n)=b := by
  have hs:0<Real.sqrt (a/n):=Real.sqrt_pos.mpr (by positivity)
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  rw [div_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity : 0≤a/n)]
  field_simp [ha.ne',hnR.ne'] <;> nlinarith
lemma dust_mass_formula {a b:ℝ} (ha:0<a) (hb:0<b) (hab:a+b=1) :
    (Real.sqrt b/Real.sqrt a)^2/(1+(Real.sqrt b/Real.sqrt a)^2)=b := by
  rw [div_pow,Real.sq_sqrt hb.le,Real.sq_sqrt ha.le]
  field_simp [ha.ne'] <;> linarith
end PairSampling
