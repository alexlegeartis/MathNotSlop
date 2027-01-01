import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
open Finset
namespace Sharp
variable {J : Type*} [Fintype J]
lemma missing (u : J → ℝ) (hu : ∀ j, 0 ≤ u j) (hs : ∑ j, u j = 1)
    (k l : J) (hk : ∀ j, u j ≤ u k) (h : l ≠ k) :
    u l ≤ 1 - ∑ j, u j ^ 2 := by
  classical
  have he : u l ≤ ∑ j ∈ univ.erase k, u j :=
    single_le_sum (f := u) (fun j _ => hu j) (mem_erase.mpr ⟨h, mem_univ _⟩)
  have hh := sum_erase_add univ u (mem_univ k)
  have hb : ∑ j, u j ^ 2 ≤ u k := calc
    _ ≤ ∑ j, u j * u k := sum_le_sum fun j _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hk j) (hu j)
    _ = u k := by rw [← sum_mul, hs, one_mul]
  linarith

lemma product (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : ∑ j, t j = 1) (l : J) :
    ∏ j, t j ≤ t l := by
  classical
  have h : ∏ j ∈ univ.erase l, t j ≤ 1 := prod_le_one (fun j _ => ht j)
    (fun j _ => (single_le_sum (f := t) (fun i _ => ht i) (mem_univ j)).trans hs.le)
  calc
    _ = (∏ j ∈ univ.erase l, t j) * t l := (prod_erase_mul univ t (mem_univ l)).symm
    _ ≤ 1 * t l := mul_le_mul_of_nonneg_right h (ht l)
    _ = _ := one_mul _
end Sharp
