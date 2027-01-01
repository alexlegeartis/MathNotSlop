import Base
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
namespace Sakata
open Real
noncomputable section
variable {ι : Type*} [Fintype ι]
def softLine (a d : ι → ℝ) (C B Q t : ℝ) :=
  (∑ i, exp (a i + t * d i)) + C + t*B + t^2*Q
def softSlope (a d : ι → ℝ) (B Q t : ℝ) :=
  (∑ i, exp (a i + t * d i) * d i) + B + 2*t*Q

lemma softLine_deriv (a d : ι → ℝ) (C B Q t : ℝ) :
    HasDerivAt (softLine a d C B Q) (softSlope a d B Q t) t := by
  have h : HasDerivAt (fun s => ∑ i, exp (a i + s * d i))
      (∑ i, exp (a i + t * d i) * d i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id' t).mul_const (d i)).const_add (a i)).exp
  unfold softLine softSlope
  have H := ((h.add_const C).add ((hasDerivAt_id' t).mul_const B)).add (((hasDerivAt_id' t).pow 2).mul_const Q)
  simpa [Pi.add_def,Pi.pow_def] using H

lemma softSlope_deriv (a d : ι → ℝ) (B Q t : ℝ) :
    ∃ z, HasDerivAt (softSlope a d B Q) z t ∧ 2*Q ≤ z := by
  have h : HasDerivAt (fun s => ∑ i, exp (a i + s * d i) * d i)
      (∑ i, exp (a i + t * d i) * d i ^ 2) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa [pow_two, mul_assoc] using
      ((((hasDerivAt_id' t).mul_const (d i)).const_add (a i)).exp.mul_const (d i))
  refine ⟨(∑ i, exp (a i + t * d i) * d i ^ 2) + 2*Q, ?_, ?_⟩
  · unfold softSlope
    simpa [Pi.add_def] using (h.add_const B).add (((hasDerivAt_id' t).const_mul 2).mul_const Q)
  · exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)

lemma softLine_support (a d : ι → ℝ) (C B Q : ℝ) :
    softLine a d C B Q 0 + softSlope a d B Q 0 + Q ≤ softLine a d C B Q 1 := by
  have h : (∑ i, exp (a i)) + (∑ i, exp (a i) * d i) ≤ ∑ i, exp (a i + d i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d i)) (Real.exp_pos (a i)).le]
  simp [softLine, softSlope] <;> try linarith
end
end Sakata
