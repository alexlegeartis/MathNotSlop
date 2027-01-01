import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Synge
noncomputable section
def theta : ℂ := (Real.pi:ℂ)/6
def g (z : ℂ) : ℂ := (2*Complex.sin (theta+z)-1)/(2*Complex.sin (theta+z)*Complex.cos (theta+z)^3)
def H (z : ℂ) : ℂ := -Complex.cos (z-(Real.pi:ℂ)/3)/(2*Complex.sin (z-(Real.pi:ℂ)/3)^3)
def B (z : ℂ) : ℂ := z*(4*g (4*z)-2*g (-2*z)-4*H (4*z)+H z)
def J (c : ℂ) : ℂ := (8*c^6-4*c^4-3*c^2+1)/(c*(2*c^2-1)*(8*c^4-8*c^2+1))
def gp (w : ℂ) : ℂ := (2*Complex.cos w+1)/(2*Complex.cos w*Complex.sin w^3)
def hp (w : ℂ) : ℂ := -Complex.cos w/(2*Complex.sin w^3)
def x (n : ℕ) : ℂ := (4*Real.pi/3:ℝ) * (4:ℂ)^n
lemma x_ne (n : ℕ) : x n ≠ 0 := by
  unfold x
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero _ (by norm_num))
lemma x_succ (n : ℕ) : x (n+1)=4*x n := by
  simp [x,pow_succ]; ring
lemma x_eq (n : ℕ) : ∃ k : ℕ, x n=(4*Real.pi/3:ℝ)+(4*Real.pi:ℝ)*(k:ℂ) := by
  induction n with
  | zero => exact ⟨0,by simp [x]⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨4*k+1,?_⟩
    rw [x_succ,hk]
    push_cast
    ring
lemma J_one : J 1=2 := by norm_num [J]
lemma g_zero : g 0=0 := by
  rw [g,add_zero,theta]
  have h : Complex.sin ((Real.pi:ℂ)/6)=1/2 := by
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_sin] using congrArg (fun r : ℝ => (r:ℂ)) Real.sin_pi_div_six
  rw [h]; ring
end
end Synge
