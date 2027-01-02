import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace CMVW
open Real
lemma taylor2 {x : ℝ} (h : |x| ≤ 2) :
    exp (x/32) ≤ 1+x/32+1/256 := by
  have h1 : |x/32| ≤ 1 := by rw [abs_div]; norm_num; linarith
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
  obtain ⟨l,u⟩ := abs_le.mp h
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
lemma mean_le {p x y a b : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hx : x ≤ a) (hy : y ≤ b) :
    p*x+(1-p)*y ≤ p*a+(1-p)*b :=
  add_le_add (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hq))
lemma contract {p z x y : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hx : |x-z| ≤ 2) (hy : |y-z| ≤ 2)
    (dr : 2 ≤ z → p*(x-z)+(1-p)*(y-z) ≤ -1/4) :
    p*exp (x/32)+(1-p)*exp (y/32) ≤ (255/256)*exp (z/32)+exp (4/32) := by
  by_cases h : 2 ≤ z
  · have e := mean_le hp hq (taylor2 hx) (taylor2 hy)
    have j : p*exp ((x-z)/32)+(1-p)*exp ((y-z)/32) ≤ 255/256 := by linarith [dr h]
    have r := mul_le_mul_of_nonneg_right j (exp_pos (z/32)).le
    rw [add_mul,mul_assoc,mul_assoc (1-p),← exp_add,← exp_add,
        show (x-z)/32+z/32=x/32 by ring,show (y-z)/32+z/32=y/32 by ring] at r
    exact r.trans (le_add_of_nonneg_right (exp_pos _).le)
  · have l : exp (x/32) ≤ exp (4/32) := exp_le_exp.mpr (by linarith [(abs_le.mp hx).2])
    have m : exp (y/32) ≤ exp (4/32) := exp_le_exp.mpr (by linarith [(abs_le.mp hy).2])
    linarith [mean_le hp hq l m,exp_pos (z/32)]
lemma sq_step {z x : ℝ} (hx : |x-z| ≤ 2) :
    x^2-z^2 ≤ 2*z*(x-z)+4 := by
  obtain ⟨l,u⟩ := abs_le.mp hx
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
lemma sq_drift {p z x y : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hz : 0 ≤ z)
    (hx : |x-z| ≤ 2) (hy : |y-z| ≤ 2)
    (dr : 2 ≤ z → p*(x-z)+(1-p)*(y-z) ≤ -1/4) :
    p*(x^2-z^2)+(1-p)*(y^2-z^2) ≤ 17-z/2 := by
  have e := mean_le hp hq (sq_step hx) (sq_step hy)
  by_cases h : 2 ≤ z
  · linarith [mul_le_mul_of_nonneg_left (dr h) hz]
  · have r : p*(x-z)+(1-p)*(y-z) ≤ 2 := by
      linarith [mean_le hp hq (abs_le.mp hx).2 (abs_le.mp hy).2]
    linarith [mul_le_mul_of_nonneg_left r hz]
lemma sq_abs_step {z x : ℝ} (hz : 0 ≤ z) (hx : |x-z| ≤ 2) : |x^2-z^2| ≤ 4*z+4 := by
  obtain ⟨l,u⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (x-z),mul_le_mul_of_nonneg_left l hz]
  · linarith [sq_step hx,mul_le_mul_of_nonneg_left u hz]
end CMVW
