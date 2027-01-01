import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace CW
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem avoid (s : Finset E) : ∃ l : E →ₗ[ℝ] ℝ, ∀ x ∈ s, x ≠ 0 → l x ≠ 0 := by
  classical
  letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨l,hl⟩ := ih
    by_cases hx : x = 0
    · exact ⟨l,by simpa [hx] using hl⟩
    obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℝ hx
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset
      ((insert x s).image fun y => -(l y) / p y)
    refine ⟨l + c • p,?_⟩
    intro y hy hn he
    change l y + c * p y = 0 at he
    by_cases h : p y = 0
    · rcases Finset.mem_insert.mp hy with rfl|hs
      · exact one_ne_zero (hp.symm.trans h)
      · exact hl y hs hn (by simpa [h] using he)
    · apply hc
      exact Finset.mem_image.mpr ⟨y,hy,(div_eq_iff h).mpr (by linarith)⟩

theorem separate (s : Finset E) : ∃ m : E →ₗ[ℝ] ℝ, Set.InjOn m (↑s : Set E) := by
  classical
  letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨m,h⟩ := avoid ((s ×ˢ s).image fun p => p.1 - p.2)
  refine ⟨m,?_⟩
  intro x hx y hy he
  by_contra hn
  apply h (x-y) (Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    (sub_ne_zero.mpr hn)
  rw [map_sub, he, sub_self]
end CW
