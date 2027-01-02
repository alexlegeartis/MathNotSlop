import PolyBase
import Core
open Polynomial Set
namespace Tk
noncomputable section
def testC : ℝ := 12996/1225
def testPoly : Polynomial ℝ :=
  1-C (testC/8)*X^2+C (testC^2/192)*X^4-C (testC^3/9216)*X^6+
    C (testC^4/737280)*X^8-C (testC^5/88473600)*X^10
def testV (s : ℝ) := testPoly.eval s
def testP (s : ℝ) := testPoly.derivative.eval s
def testQ (s : ℝ) := testPoly.derivative.derivative.eval s
lemma test_dv (s : ℝ) : HasDerivAt testV (testP s) s := testPoly.hasDerivAt s
lemma test_dp (s : ℝ) : HasDerivAt testP (testQ s) s := testPoly.derivative.hasDerivAt s
lemma test_pos {s : ℝ} (hs : 0≤s) (hs' : s≤7/6) : 0<testV s := by
  let t:=s^2/((7/6:ℝ)^2)
  have ht : 0≤t := by positivity
  have ht1 : t≤1 := (div_le_iff₀ (by norm_num : 0<(7/6:ℝ)^2)).mpr (by
    simp only [one_mul]; exact pow_le_pow_left₀ hs hs' 2)
  have hn : 0≤1-t := sub_nonneg.mpr ht1
  have E : testV s = (1/1000:ℝ)+(999/1000:ℝ)*(1-t)^5+
      (319/100:ℝ)*t*(1-t)^4+
      (463921/120000-1/100:ℝ)*t^2*(1-t)^3+
      (302589719/144000000-1/100:ℝ)*t^3*(1-t)^2+
      (42583746347/96000000000-1/200:ℝ)*t^4*(1-t)+
      (5335536865199/864000000000000-1/1000:ℝ)*t^5 := by
    unfold testV testPoly testC t
    simp only [eval_add,eval_sub,eval_mul,eval_one,eval_C,eval_X,eval_pow]
    ring
  rw [E]
  positivity
lemma test_residual (s : ℝ) :
    s*testQ s+3*testP s+s*testC*testV s = -(testC^6/88473600)*s^11 := by
  unfold testQ testP testV testPoly
  simp only [derivative_add,derivative_sub,derivative_one,derivative_zero,derivative_C_mul,derivative_X,
    derivative_X_pow,eval_add,eval_sub,eval_mul,eval_one,eval_zero,eval_C,eval_X,eval_pow,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,pow_zero]
  ring
lemma testC_pos : 0<testC := by norm_num [testC]
lemma test_residual_neg {s : ℝ} (h : 0<s) : s*testQ s+3*testP s+s*testC*testV s<0 := by
  rw [test_residual]
  have H := mul_pos (div_pos (pow_pos testC_pos 6) (by norm_num : 0<(88473600:ℝ))) (pow_pos h 11)
  linarith
end
end Tk
