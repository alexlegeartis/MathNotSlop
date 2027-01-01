import Tail
import Mathlib.Algebra.Ring.GeomSum
open Finset
namespace Strauch
lemma mono_div (x a : ℝ) (k : ℕ) (h : x ≠ a) :
    x^(k+1)/(x-a) = (∑ i ∈ range (k+1), a^(k-i)*x^i) + a^(k+1)/(x-a) := by
  have hh := geom_sum₂_mul x a (k+1)
  simp only [Nat.add_sub_cancel] at hh
  have swap : (∑ i ∈ range (k+1), a^(k-i)*x^i) =
      ∑ i ∈ range (k+1), x^i*a^(k-i) := sum_congr rfl fun _ _ => mul_comm _ _
  rw [swap, ← sub_eq_iff_eq_add, ← sub_div, div_eq_iff (sub_ne_zero.mpr h)]
  exact hh.symm
end Strauch
