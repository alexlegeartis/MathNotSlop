import Base
import Mathlib.Tactic
open Set Topology TopologicalSpace
namespace FGP
theorem onto_of_external {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] {f : K → K} {F : Z → Z} {i : K → Z}
    (he : Literal f F i) (ho : ExternalOrbit (range i) F) : Function.Surjective f := by
  obtain ⟨u,hu,h0⟩ := ho
  obtain ⟨cf,hi,comm,_,_,out,dense⟩ := he
  have d : Dense (range u) := by simpa using dense u hu h0 1 (by decide)
  have sub : range u ⊆ range F := by
    rintro _ ⟨j,rfl⟩
    exact ⟨u (j-1),by rw [hu]; simp⟩
  intro x
  obtain ⟨y,hy⟩ := closure_minimal sub (isCompact_range cf).isClosed (d (i x))
  have hy' : y ∈ range i := by
    by_contra h
    exact out (show y ∈ (range i)ᶜ from h) ⟨x,hy.symm⟩
  obtain ⟨v,rfl⟩ := hy'
  exact ⟨v,hi.injective ((comm v).symm.trans hy)⟩
end FGP
