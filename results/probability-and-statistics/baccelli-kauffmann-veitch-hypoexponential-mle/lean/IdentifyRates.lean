import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Polynomial Finset
namespace BKV
variable {ι : Type*} [Fintype ι]
lemma rootsLinear (r : ι → ℝ) :
    (∏ i, (X - C (r i) : ℝ[X])).roots = (univ : Finset ι).val.map r := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _))]
  simp_rw [Polynomial.roots_X_sub_C]
  rw [Multiset.bind_singleton]

lemma identify_rates (r t : ι → ℝ)
    (H : ∀ s : ℝ, 0 < s → ∏ i, (1+r i*s) = ∏ i, (1+t i*s)) :
    (univ : Finset ι).val.map r = (univ : Finset ι).val.map t := by
  suffices he : (∏ i, (X - C (r i) : ℝ[X])) = ∏ i, (X - C (t i) : ℝ[X]) by
    rw [← rootsLinear r, ← rootsLinear t,he]
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Iio_infinite (0:ℝ)).mono
  intro x hx
  have hn : x < 0 := hx
  have hx0 : x ≠ 0 := hn.ne
  have E (u : ι → ℝ) : Polynomial.eval x (∏ i, (X-C (u i):ℝ[X])) =
      (∏ _i : ι, x) * ∏ i, (1+u i*(-x)⁻¹) := by
    rw [eval_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [eval_sub,eval_X,eval_C,inv_neg]
    field_simp
    <;> ring
  exact (E r).trans ((congrArg (fun z => (∏ _i : ι, x) * z)
    (H _ (inv_pos.mpr (neg_pos.mpr hn)))).trans (E t).symm)
end BKV
