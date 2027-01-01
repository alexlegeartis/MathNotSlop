import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic
open scoped BigOperators Polynomial
namespace Winter
open Polynomial
noncomputable section

/-- Finite-height lemma using integrality, valid for arbitrary real polynomial radicands. -/
theorem finite_radical_height {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) :
    Set.Finite {t : ℝ | ∃ y : ι → ℝ, (∀ i, y i ^ 2 = (p i).eval t) ∧
      t * (∑ i, y i) ^ 2 = 1} := by
  classical
  let S := {t : ℝ | ∃ y : ι → ℝ, (∀ i, y i ^ 2 = (p i).eval t) ∧
      t * (∑ i, y i) ^ 2 = 1}
  let f : ℝ[X] →+* (S → ℝ) :=
    RingHom.pi (fun t : S => Polynomial.evalRingHom t.1)
  let y (i : ι) (t : S) : ℝ := (Classical.choose t.2) i
  have hy (i : ι) (t : S) : y i t ^ 2 = (p i).eval t.1 :=
    (Classical.choose_spec t.2).1 i
  let : Algebra ℝ[X] (S → ℝ) := f.toAlgebra
  have hf (a : ℝ[X]) (t : S) : algebraMap ℝ[X] (S → ℝ) a t = a.eval t.1 := rfl
  have hi (i : ι) : IsIntegral ℝ[X] (y i) := by
    refine ⟨X ^ 2 - C (p i), monic_X_pow_sub_C _ (by decide), ?_⟩
    ext t
    simp [hf, Pi.pow_apply, hy]
  have hs : IsIntegral ℝ[X] (∑ i, y i) := by
    exact IsIntegral.sum _ (fun i _ => hi i)
  let z : S → ℝ := (∑ i, y i) ^ 2
  obtain ⟨q, hq, hz⟩ := hs.pow 2
  change aeval z q = 0 at hz
  let N := q.natDegree
  let P : ℝ[X] := ∑ i ∈ Finset.range (N+1), q.coeff i * X ^ (N-i)
  have hP0 : P.eval 0 = 1 := by
    change (evalRingHom 0) P = 1
    simp only [P, map_sum, map_mul, map_pow, coe_evalRingHom, eval_X]
    rw [Finset.sum_eq_single N]
    · simp [N, hq.coeff_natDegree]
    · intro i hi hin
      have hilt : i < N := by
        have := Finset.mem_range.mp hi
        omega
      have hn : N-i ≠ 0 := by omega
      simp [zero_pow hn]
    · simp
  have hPne : P ≠ 0 := by
    intro h
    rw [h] at hP0
    simp at hP0
  have hroot (t : S) : P.eval t.1 = 0 := by
    have ht : t.1 * z t = 1 := by
      simpa [z, y, Finset.sum_apply, Pi.pow_apply] using (Classical.choose_spec t.2).2
    have hz' : ∑ i ∈ Finset.range (N+1), (q.coeff i).eval t.1 * z t ^ i = 0 := by
      have hh := congrFun hz t
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hh
      simpa [N, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, hf] using hh
    calc
      P.eval t.1 = ∑ i ∈ Finset.range (N+1), (q.coeff i).eval t.1 * t.1 ^ (N-i) := by
        change (evalRingHom t.1) P = _
        simp only [P, map_sum, map_mul, map_pow, coe_evalRingHom, eval_X]
      _ = ∑ i ∈ Finset.range (N+1), t.1 ^ N * ((q.coeff i).eval t.1 * z t ^ i) := by
        apply Finset.sum_congr rfl
        intro i him
        have hiN : i ≤ N := by
          have := Finset.mem_range.mp him
          omega
        have hpow : t.1 ^ N = t.1 ^ (N-i) * t.1 ^ i := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        calc
          _ = (q.coeff i).eval t.1 * t.1 ^ (N-i) * (t.1 * z t)^i := by rw [ht, one_pow, mul_one]
          _ = _ := by rw [mul_pow]; ring
      _ = 0 := by rw [← Finset.mul_sum, hz', mul_zero]
  have hfin : Set.Finite {t : ℝ | P.eval t = 0} := by
    exact (Polynomial.finite_setOfPred_isRoot hPne)
  exact hfin.subset (fun t ht => hroot ⟨t, ht⟩)

end
end Winter
