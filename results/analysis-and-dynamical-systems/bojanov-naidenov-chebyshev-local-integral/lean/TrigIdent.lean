import Polys
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace BN
open Polynomial
theorem T_cos (n : Nat) (θ : ℝ) :
    (T n).eval (Real.cos θ) = Real.cos ((n:ℝ)*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n h₀ h₁ =>
    rw [T]
    simp only [eval_sub,eval_mul,eval_C,eval_X,h₀,h₁]
    have hplus : ((n+2:Nat):ℝ)*θ = ((n+1:Nat):ℝ)*θ+θ := by push_cast; ring
    have hminus : (n:ℝ)*θ = ((n+1:Nat):ℝ)*θ-θ := by push_cast; ring
    rw [hplus,Real.cos_add,hminus,Real.cos_sub]
    ring

theorem U_cos_sin (n : Nat) (θ : ℝ) :
    (U n).eval (Real.cos θ) * Real.sin θ =
      Real.sin ((n+1:Nat)*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one =>
    simp [U]
    have h := Real.sin_two_mul θ
    simpa [mul_assoc,mul_comm,mul_left_comm] using h.symm
  | more n h₀ h₁ =>
    rw [U]
    simp only [eval_sub,eval_mul,eval_C,eval_X]
    have H : (2 * Real.cos θ * (U (n+1)).eval (Real.cos θ) -
      (U n).eval (Real.cos θ))*Real.sin θ =
        2*Real.cos θ*((U (n+1)).eval (Real.cos θ)*Real.sin θ) -
          (U n).eval (Real.cos θ)*Real.sin θ := by ring
    rw [H,h₀,h₁]
    have hplus : ((n+2+1:Nat):ℝ)*θ = ((n+1+1:Nat):ℝ)*θ+θ := by push_cast; ring
    have hminus : ((n+1:Nat):ℝ)*θ = ((n+1+1:Nat):ℝ)*θ-θ := by push_cast; ring
    rw [hplus,Real.sin_add,hminus,Real.sin_sub]
    ring

theorem T_absIndex_cos (n j : Nat) (θ : ℝ) :
    (T (absIndex n j)).eval (Real.cos θ) =
      Real.cos (((n:ℝ)-(j:ℝ)-1)*θ) := by
  rw [T_cos]
  unfold absIndex
  split
  · rename_i h
    rw [Nat.cast_sub h]
    push_cast
    congr 1 <;> ring
  · rename_i h
    rw [Nat.cast_sub (by omega : n≤j+1)]
    push_cast
    rw [← Real.cos_neg (((n:ℝ)-(j:ℝ)-1)*θ)]
    congr 1 <;> ring


#print axioms T_cos
#print axioms U_cos_sin
end BN
