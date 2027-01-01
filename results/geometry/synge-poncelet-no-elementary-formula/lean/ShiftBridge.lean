import Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
open Polynomial
namespace Synge
theorem no_shift_on_infinite {K : Type*} [Field K] (p q : K[X]) (a c : K)
    (ha : a ≠ 0) (hinj : Function.Injective (fun n : ℕ => a^n))
    (hc : c ≠ 0) (hq : q ≠ 0) {s : Set K} (hs : s.Infinite)
    (h : ∀ x ∈ s, q.eval x ≠ 0 → q.eval (a*x) ≠ 0 →
      p.eval x / q.eval x - p.eval (a*x) / q.eval (a*x) = c) : False := by
  classical
  apply shift_obstruction p q a c ha hinj hc hq
  apply Polynomial.eq_of_infinite_eval_eq
  have ht : (q.comp (C a * X)) ≠ 0 := by
    intro he
    have H := congrArg Polynomial.leadingCoeff he
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X a ha]; decide),
      leadingCoeff_C_mul_X,leadingCoeff_zero] at H
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hq) (pow_ne_zero _ ha)) H
  apply (hs.diff ((q.roots.toFinset.finite_toSet).union
    ((q.comp (C a * X)).roots.toFinset.finite_toSet))).mono
  rintro x ⟨hx,hn⟩
  have h₁ : q.eval x ≠ 0 := fun e => hn (Or.inl (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hq).mpr e)))
  have h₂ : q.eval (a*x) ≠ 0 := by
    intro e
    apply hn
    right
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots ht).mpr
    simpa [Polynomial.IsRoot,eval_comp] using e
  have H := h x hx h₁ h₂
  field_simp at H
  simp only [Set.mem_setOf_eq,eval_sub,eval_mul,eval_comp,eval_C,eval_X]
  linear_combination H
end Synge
