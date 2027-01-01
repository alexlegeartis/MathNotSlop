import Model
import LogBounds
open Set
namespace Matejicka
noncomputable section

def den (h : ℝ) : ℝ := 2*h*(Real.exp h)^2-(Real.exp h)^2+1
def num (h : ℝ) : ℝ := (Real.exp h)^2-1-2*h

lemma exp_sq (h : ℝ) : (Real.exp h)^2=Real.exp (2*h) := by
  rw [pow_two,←Real.exp_add]
  congr 1
  ring

lemma den_pos {h : ℝ} (hh : 0 < h) : 0 < den h := by
  have E := Real.add_one_lt_exp (show -(2*h) ≠ 0 by linarith)
  have H := mul_lt_mul_of_pos_right E (Real.exp_pos (2*h))
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at H
  unfold den
  rw [exp_sq]
  linarith

lemma num_pos {h : ℝ} (hh : 0 < h) : 0 < num h := by
  unfold num
  rw [exp_sq]
  linarith [Real.add_one_lt_exp (show 2*h ≠ 0 by linarith)]

lemma T_eq (h : ℝ) : T h=num h/den h := rfl

theorem T_lower {h : ℝ} (hh : 0 < h) : Real.exp (-(2*h/3)) < T h := by
  let x := Real.exp (2*h/3)
  have hx : 1 < x := Real.one_lt_exp_iff.mpr (by linarith)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have H := RatioBounds.lower_log hx
  have hlog : Real.log x=2*h/3 := Real.log_exp _
  rw [hlog] at H
  have H' := (lt_div_iff₀ (show 0 < 3*(x+x^3) by positivity)).mp H
  have E : (Real.exp h)^2=x^3 := by
    rw [exp_sq]
    unfold x
    rw [pow_succ,pow_two,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [T_eq,Real.exp_neg,lt_div_iff₀ (den_pos hh)]
  change x⁻¹*den h < num h
  rw [inv_mul_eq_div,div_lt_iff₀ hx0]
  unfold den num
  rw [E]
  nlinarith [H']

theorem T_upper {h : ℝ} (hh : 0 < h) : T h < (1+2*Real.exp (-h))/3 := by
  let r:=Real.exp h
  have hr : 1 < r := Real.one_lt_exp_iff.mpr hh
  have hr0 : 0 < r := Real.exp_pos h
  have H := RatioBounds.upper_log hr
  have hlog : Real.log r=h := Real.log_exp _
  rw [hlog] at H
  have H' := (div_lt_iff₀ (show 0 < r*(r^2+2*r+3) by positivity)).mp H
  rw [T_eq,Real.exp_neg,div_lt_iff₀ (den_pos hh)]
  change num h < (1+2*r⁻¹)/3*den h
  have E : (1+2*r⁻¹)/3=(r+2)/(3*r) := by field_simp [hr0.ne'] <;> ring
  rw [E]
  have F : (r+2)/(3*r)*den h=(r+2)*den h/(3*r) := by ring
  rw [F,lt_div_iff₀ (show 0 < 3*r by positivity)]
  unfold num den
  change (r^2-1-2*h)*(3*r) < (r+2)*(2*h*r^2-r^2+1)
  nlinarith [H']

lemma exp_shape (s h : ℝ) :
    Real.exp (s+h+h)=Real.exp s*(Real.exp h)^2 := by
  rw [exp_sq,←Real.exp_add]
  congr 1
  ring

lemma sqrt_shape (s h : ℝ) :
    Real.sqrt (Real.exp s*Real.exp (s+h+h))=Real.exp (s+h) := by
  have E : Real.exp s*Real.exp (s+h+h)=(Real.exp (s+h))^2 := by
    rw [←Real.exp_add,exp_sq]
    congr 1
    ring
  rw [E,Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _)]

lemma L_shape (s h : ℝ) (hh : 0 < h) :
    L (Real.exp s) (Real.exp (s+h+h)) =
      Real.exp s*((Real.exp h)^2-1)/(2*h) := by
  unfold L
  rw [Real.log_exp,Real.log_exp,exp_shape]
  congr 1 <;> ring

/-- Exact factorization of the original expression in logarithmic coordinates. -/
theorem D_shape (s h : ℝ) (hh : 0 < h) :
    D (Real.exp s) (Real.exp (s+h+h)) =
      (Real.exp s/(2*h))*den h*
        ((F (s+h+h)-F (s+h))-T h*(F (s+h)-F s)) := by
  have hd := den_pos hh
  rw [D,L_shape s h hh,sqrt_shape,exp_shape,T_eq]
  have C : (Real.exp s/(2*h))*den h*
        ((F (s+h+h)-F (s+h))-num h/den h*(F (s+h)-F s)) =
      (Real.exp s/(2*h))*(den h*(F (s+h+h)-F (s+h))-num h*(F (s+h)-F s)) := by
    field_simp [hh.ne',hd.ne'] <;> ring
  rw [C]
  unfold F num den
  have E : Real.exp (s+h+h)=Real.exp s*(Real.exp h)^2 := exp_shape s h
  rw [E]
  field_simp [hh.ne'] <;> ring

end
end Matejicka
