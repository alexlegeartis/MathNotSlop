import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Polynomial
namespace Mykh
lemma moment_bound {ι : Type*} (t : ι → ℝ) (ht : Function.Injective t)
    (A : Finset ι) (β : ι) (hβ : β ∈ A) :
    ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, ∀ b : ι → ℝ,
      |b β| ≤ c * ∑ j ∈ Finset.range J, |∑ i ∈ A, t i ^ j * b i| := by
  classical
  let P : ℝ[X] := ∏ i ∈ A.erase β, (X - C (t i)) * C ((t β - t i)⁻¹)
  have hb : P.eval (t β) = 1 := by
    unfold P
    rw [eval_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    have hn := sub_ne_zero.mpr (ht.ne (Finset.mem_erase.mp hi).1.symm)
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    exact mul_inv_cancel₀ hn
  have hz (i : ι) (hi : i ∈ A) (hne : i ≠ β) : P.eval (t i) = 0 := by
    unfold P
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,hi⟩) (by simp)
  let S := Finset.range (P.natDegree+1)
  let K := ∑ j ∈ S, |P.coeff j|
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K+1,by linarith,P.natDegree+1,fun b => ?_⟩
  let m := fun j : ℕ => ∑ i ∈ A, t i ^ j * b i
  have he : b β = ∑ j ∈ S, P.coeff j * m j := by
    calc
      _ = ∑ i ∈ A, P.eval (t i) * b i := by
        rw [Finset.sum_eq_single_of_mem β hβ (fun i hi hne => by rw [hz i hi hne,zero_mul]),hb,one_mul]
      _ = ∑ i ∈ A, ∑ j ∈ S, P.coeff j * (t i ^ j * b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [eval_eq_sum_range, Finset.sum_mul]
        simp only [S,mul_assoc]
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [he,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [abs_mul]
  have hle : |P.coeff j| ≤ K := Finset.single_le_sum (f:=fun i => |P.coeff i|)
    (fun i _ => abs_nonneg _) hj
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
end Mykh
