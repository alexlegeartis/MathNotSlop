import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Real.Basic
open Set
namespace Fair
theorem avoid_internal {T I : Type*} [Finite I] {U : Set T}
    (hu : U.Infinite) (d : I → T → ℝ) (hd : ∀ i, InjOn (d i) U) :
    {x ∈ U | ∀ i, d i x ≠ 0}.Infinite := by
  classical
  have H (i : I) : {x ∈ U | d i x = 0}.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact hd i hx.1 hy.1 (hx.2.trans hy.2.symm)
  intro bad
  apply hu
  apply (bad.union (finite_iUnion H)).subset
  intro x hx
  by_cases e : ∀ i, d i x ≠ 0
  · exact Or.inl ⟨hx,e⟩
  · obtain ⟨i,hi⟩ := not_forall.mp e
    exact Or.inr (mem_iUnion.mpr ⟨i,hx,not_not.mp hi⟩)
end Fair
