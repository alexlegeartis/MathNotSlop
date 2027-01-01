import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
namespace Stroethoff
open Complex
open scoped ComplexConjugate
variable {H : ℂ → ℂ}
lemma no_conj_diff (h : DifferentiableAt ℂ H 0) (hn : deriv H 0 ≠ 0) :
    ¬ DifferentiableAt ℂ (fun z => conj (H z)) 0 := by
  intro hc
  have a := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have b := hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have e := ((Complex.conjCLE.hasFDerivAt).comp (0 : ℂ) a).unique b
  have E (z : ℂ) : conj (z * deriv H 0) =
      z * deriv (fun z => conj (H z)) 0 :=
    DFunLike.congr_fun e z
  have h1 := E 1
  simp only [one_mul] at h1
  have hi := E I
  rw [map_mul,Complex.conj_I,← h1,neg_mul] at hi
  have hz : I * conj (deriv H 0) = 0 := by linear_combination (-1 / 2 : ℂ) * hi
  exact (mul_ne_zero I_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hn)) hz
lemma square_ne (h : DifferentiableAt ℂ H 0) (hn : deriv H 0 ≠ 0) (hv : H 0 ≠ 0) :
    deriv (fun z => H z ^ 2) 0 ≠ 0 := by
  have e := (h.hasDerivAt.pow 2).deriv
  change deriv (H ^ 2) 0 ≠ 0
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hv)) hn
lemma real_sum_neither (h : DifferentiableAt ℂ H 0) (hn : deriv H 0 ≠ 0) (c : ℂ) :
    ¬ DifferentiableAt ℂ (fun z => H z + conj (H z) + c) 0 ∧
    ¬ DifferentiableAt ℂ (fun z => conj (H z + conj (H z) + c)) 0 := by
  constructor
  · intro e
    apply no_conj_diff h hn
    convert! (e.sub_const c).sub h using 1 <;> try rfl
    funext z; simp
  · intro e
    apply no_conj_diff h hn
    convert! (e.sub_const (conj c)).sub h using 1 <;> try rfl
    funext z; simp
end Stroethoff
