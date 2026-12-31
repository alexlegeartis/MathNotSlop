import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open scoped BigOperators
namespace Kolyada
noncomputable section

def Q (x : ℝ) : ℝ := max x 0 ^ 3
def S (x : ℝ) : ℝ :=
  (Q (x+3) - 2*Q (x+2) + Q (x+1) - Q (x-1) + 2*Q (x-2) - Q (x-3))/6

theorem S_left {x : ℝ} (h : x ≤ -3) : S x = 0 := by
  unfold S Q
  rw [max_eq_right (by linarith : x+3 ≤ 0), max_eq_right (by linarith : x+2 ≤ 0),
    max_eq_right (by linarith : x+1 ≤ 0), max_eq_right (by linarith : x-1 ≤ 0),
    max_eq_right (by linarith : x-2 ≤ 0), max_eq_right (by linarith : x-3 ≤ 0)]
  ring

theorem S_right {x : ℝ} (h : 3 ≤ x) : S x = 4 := by
  unfold S Q
  rw [max_eq_left (by linarith : 0 ≤ x+3), max_eq_left (by linarith : 0 ≤ x+2),
    max_eq_left (by linarith : 0 ≤ x+1), max_eq_left (by linarith : 0 ≤ x-1),
    max_eq_left (by linarith : 0 ≤ x-2), max_eq_left (by linarith : 0 ≤ x-3)]
  ring

theorem S_mid {x : ℝ} (ha : -1 ≤ x) (hb : x ≤ 1) : S x = x+2 := by
  unfold S Q
  rw [max_eq_left (by linarith : 0 ≤ x+3), max_eq_left (by linarith : 0 ≤ x+2),
    max_eq_left (by linarith : 0 ≤ x+1), max_eq_right (by linarith : x-1 ≤ 0),
    max_eq_right (by linarith : x-2 ≤ 0), max_eq_right (by linarith : x-3 ≤ 0)]
  ring

theorem S_low {x : ℝ} (ha : -3 ≤ x) (hb : x ≤ -2) :
    S x = (x+3)^3/6 := by
  unfold S Q
  rw [max_eq_left (by linarith : 0 ≤ x+3), max_eq_right (by linarith : x+2 ≤ 0),
    max_eq_right (by linarith : x+1 ≤ 0), max_eq_right (by linarith : x-1 ≤ 0),
    max_eq_right (by linarith : x-2 ≤ 0), max_eq_right (by linarith : x-3 ≤ 0)]
  ring

theorem S_low2 {x : ℝ} (ha : -2 ≤ x) (hb : x ≤ -1) :
    S x = ((x+3)^3-2*(x+2)^3)/6 := by
  unfold S Q
  rw [max_eq_left (by linarith : 0 ≤ x+3), max_eq_left (by linarith : 0 ≤ x+2),
    max_eq_right (by linarith : x+1 ≤ 0), max_eq_right (by linarith : x-1 ≤ 0),
    max_eq_right (by linarith : x-2 ≤ 0), max_eq_right (by linarith : x-3 ≤ 0)]
  ring

theorem S_symm (x : ℝ) : S (-x) = 4-S x := by
  have q (t : ℝ) : Q t-Q (-t)=t^3 := by
    unfold Q
    rcases le_total t 0 with h|h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h,max_eq_right (by linarith)]
      ring
  unfold S
  have e1 := q (x-3)
  have e2 := q (x-2)
  have e3 := q (x-1)
  have e4 := q (x+1)
  have e5 := q (x+2)
  have e6 := q (x+3)
  rw [show -x+3= -(x-3) by ring, show -x+2= -(x-2) by ring,
      show -x+1= -(x-1) by ring, show -x-1= -(x+1) by ring,
      show -x-2= -(x+2) by ring, show -x-3= -(x+3) by ring]
  linear_combination (-e1 + 2*e2 - e3 + e4 - 2*e5 + e6)/6

theorem S_low_range {x : ℝ} (hx : x ≤ 0) : 0 ≤ S x ∧ S x ≤ 2 := by
  by_cases h3 : x ≤ -3
  · rw [S_left h3]; norm_num
  by_cases h2 : x ≤ -2
  · rw [S_low (by linarith) h2]
    have h : 0 ≤ x+3 := by linarith
    have hh : x+3 ≤ 1 := by linarith
    constructor
    · positivity
    · have hhh := pow_le_pow_left₀ h hh 3; norm_num at hhh; linarith
  by_cases h1 : x ≤ -1
  · rw [S_low2 (by linarith) h1]
    have h : 0 ≤ x+2 := by linarith
    have hh : x+2 ≤ 1 := by linarith
    have hi : 0 ≤ x+3 := by linarith
    have hi' : x+3 ≤ 2 := by linarith
    have hpow := pow_le_pow_left₀ hi hi' 3
    have hpow2 := pow_nonneg h 3
    have h1' := mul_nonneg (sq_nonneg (x+2)) (show 0 ≤ 1-(x+2) by linarith)
    constructor
    · nlinarith [sq_nonneg (x+2)]
    · nlinarith
  rw [S_mid (by linarith) (by linarith)]
  constructor <;> linarith

theorem S_range (x : ℝ) : 0 ≤ S x ∧ S x ≤ 4 := by
  by_cases h : x ≤ 0
  · have := S_low_range h
    constructor <;> linarith
  have h' := S_low_range (x := -x) (by linarith)
  rw [S_symm] at h'
  constructor <;> linarith

theorem S_below_mid {x : ℝ} (hx : x < 0) : S x < 2 := by
  by_cases h3 : x ≤ -3
  · rw [S_left h3]; norm_num
  by_cases h2 : x ≤ -2
  · rw [S_low (by linarith) h2]
    have hpow := pow_le_pow_left₀ (show 0 ≤ x+3 by linarith) (show x+3 ≤ 1 by linarith) 3
    norm_num at hpow
    linarith
  by_cases h1 : x ≤ -1
  · rw [S_low2 (by linarith) h1]
    have hpow := pow_le_pow_left₀ (show 0 ≤ x+3 by linarith) (show x+3 ≤ 2 by linarith) 3
    norm_num at hpow
    nlinarith [pow_nonneg (show 0 ≤ x+2 by linarith) 3]
  rw [S_mid (by linarith) (by linarith)]
  linarith

theorem S_above_mid {x : ℝ} (hx : 0 < x) : 2 < S x := by
  have h := S_below_mid (x := -x) (by linarith)
  rw [S_symm] at h
  linarith

theorem S_cont : Continuous S := by unfold S Q; fun_prop

def d2 (f : ℝ → ℝ) (h x : ℝ) := f (x+2*h)-2*f (x+h)+f x
def d3 (f : ℝ → ℝ) (h x : ℝ) := f (x+3*h)-3*f (x+2*h)+3*f (x+h)-f x
def dif (k : ℕ) (f : ℝ → ℝ) (h : ℝ) : ℝ → ℝ := if k=2 then d2 f h else d3 f h

theorem d2_Q {x h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hx : x ≤ 6) :
    |d2 Q h x| ≤ 42*h^2 := by
  unfold d2 Q
  by_cases h0 : 0 ≤ x
  · rw [max_eq_left (by linarith : 0 ≤ x+2*h),max_eq_left (by linarith : 0 ≤ x+h),max_eq_left h0]
    have eq : (x+2*h)^3-2*(x+h)^3+x^3 = 6*(x+h)*h^2 := by ring
    rw [eq,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
  by_cases h1 : 0 ≤ x+h
  · rw [max_eq_left (by linarith : 0 ≤ x+2*h),max_eq_left h1,max_eq_right (by linarith : x ≤ 0)]
    have eq : (x+2*h)^3-2*(x+h)^3+0^3 = 6*(x+h)*h^2-x^3 := by ring
    rw [eq,abs_of_nonneg (by nlinarith [mul_nonneg h1 (sq_nonneg h), pow_nonneg (show 0 ≤ -x by linarith) 3])]
    have hp := pow_le_pow_left₀ (show 0 ≤ -x by linarith) (show -x ≤ h by linarith) 3
    have hp2 := mul_le_mul_of_nonneg_right hh1 (sq_nonneg h)
    have hp3 := mul_le_mul_of_nonneg_right (show 6*(x+h) ≤ 6 by linarith) (sq_nonneg h)
    nlinarith
  by_cases h2 : 0 ≤ x+2*h
  · rw [max_eq_left h2,max_eq_right (by linarith : x+h ≤ 0),max_eq_right (by linarith : x ≤ 0)]
    norm_num
    have hp := pow_le_pow_left₀ h2 (show x+2*h ≤ h by linarith) 3
    have hp2 := mul_le_mul_of_nonneg_right hh1 (sq_nonneg h)
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  rw [max_eq_right (by linarith : x+2*h ≤ 0),max_eq_right (by linarith : x+h ≤ 0),max_eq_right (by linarith : x ≤ 0)]
  norm_num
  positivity

theorem d3_Q {x h : ℝ} (hh : 0 < h) : |d3 Q h x| ≤ 8*h^3 := by
  unfold d3 Q
  by_cases h0 : 0 ≤ x
  · rw [max_eq_left (by linarith : 0 ≤ x+3*h),max_eq_left (by linarith : 0 ≤ x+2*h),max_eq_left (by linarith : 0 ≤ x+h),max_eq_left h0]
    rw [show (x+3*h)^3-3*(x+2*h)^3+3*(x+h)^3-x^3=6*h^3 by ring,abs_of_nonneg (by positivity)]
    nlinarith [pow_nonneg hh.le 3]
  by_cases h1 : 0 ≤ x+h
  · rw [max_eq_left (by linarith : 0 ≤ x+3*h),max_eq_left (by linarith : 0 ≤ x+2*h),max_eq_left h1,max_eq_right (by linarith : x ≤ 0)]
    rw [show (x+3*h)^3-3*(x+2*h)^3+3*(x+h)^3-0^3=6*h^3+x^3 by ring]
    have hp := pow_le_pow_left₀ (show 0 ≤ -x by linarith) (show -x ≤ h by linarith) 3
    have hq := pow_nonneg (show 0 ≤ -x by linarith) 3
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg hh.le 3]
  by_cases h2 : 0 ≤ x+2*h
  · rw [max_eq_left (by linarith : 0 ≤ x+3*h),max_eq_left h2,max_eq_right (by linarith : x+h ≤ 0),max_eq_right (by linarith : x ≤ 0)]
    set y := x+2*h with hy
    have hyh : y ≤ h := by linarith [hy]
    have hy0 : 0 ≤ y := h2
    have hp := pow_le_pow_left₀ hy0 hyh 3
    have hp2 := pow_le_pow_left₀ (show 0 ≤ y+h by positivity) (show y+h ≤ 2*h by linarith) 3
    rw [show x+3*h=y+h by linarith [hy]]
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg hy0 3,pow_nonneg (show 0 ≤ y+h by positivity) 3,pow_nonneg hh.le 3]
  by_cases h3 : 0 ≤ x+3*h
  · rw [max_eq_left h3,max_eq_right (by linarith : x+2*h ≤ 0),max_eq_right (by linarith : x+h ≤ 0),max_eq_right (by linarith : x ≤ 0)]
    norm_num
    rw [abs_of_nonneg (by positivity)]
    have hp := pow_le_pow_left₀ h3 (show x+3*h ≤ h by linarith) 3
    nlinarith [pow_nonneg hh.le 3]
  rw [max_eq_right (by linarith : x+3*h ≤ 0),max_eq_right (by linarith : x+2*h ≤ 0),max_eq_right (by linarith : x+h ≤ 0),max_eq_right (by linarith : x ≤ 0)]
  norm_num
  positivity
end
end Kolyada
