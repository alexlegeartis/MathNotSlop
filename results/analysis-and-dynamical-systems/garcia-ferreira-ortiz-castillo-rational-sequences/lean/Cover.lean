import Reduce
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Bases
open Set TopologicalSpace
namespace RationalSeq
noncomputable def rowE : ℕ ≃ Marker.Row := by
  letI : Infinite Marker.Row := Infinite.of_injective
    (fun n : ℕ => (⟨n,fun _ => 0⟩ : Marker.Row))
    (fun _ _ h => congrArg Sigma.fst h)
  exact Classical.choice inferInstance
lemma cover_of_basis {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    (hz : IsTopologicalBasis {s : Set Y | IsClopen s}) : Covering Y := by
  intro U hu
  let I := {s : Set Y // IsClopen s ∧ s ⊆ U}
  letI : Nonempty I := ⟨⟨∅,isClopen_empty,empty_subset _⟩⟩
  have h : U ⊆ ⋃ i : I, i.val := by
    intro y hy
    obtain ⟨s,hs,hys,hsu⟩ := hz.mem_nhds_iff.mp (hu.mem_nhds hy)
    exact mem_iUnion.mpr ⟨⟨s,hs,hsu⟩,hys⟩
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    (fun i : I => i.val) (fun i => i.property.1.isOpen) h
  refine ⟨fun k => (f k).val,fun k => (f k).property.1,fun y => ⟨fun hy => mem_iUnion.mp (hf hy),?_⟩⟩
  rintro ⟨k,hk⟩
  exact (f k).property.2 hk
lemma dPull {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {S : Set Y} (h : D2 n S) {f : X → Y} (hf : Continuous f) : D2 n (f ⁻¹' S) := by
  obtain ⟨U,hm,hp,rfl⟩ := h
  refine ⟨fun i => f ⁻¹' U i,fun _ _ h => preimage_mono (hm h),?_,?_⟩
  · intro i
    obtain ⟨F,hF,e⟩ := hp i
    refine ⟨fun j k => f ⁻¹' F j k,fun j k => (hF j k).preimage hf,?_⟩
    simp only [e,preimage_iInter,preimage_iUnion]
  · simp only [preimage_iUnion,preimage_diff]
def StrictInput : Prop :=
  ∀ n m : ℕ, n < m → ∃ S : Set C, D2 m S ∧ ¬D2 n S
lemma exact_lower (H : StrictInput) {X : Type*} [TopologicalSpace X] {n m : ℕ}
    (h : n < m) (A : Set X)
    (red : ∀ S : Set C, D2 m S → ∃ f : C → X, Continuous f ∧ f ⁻¹' A = S) :
    ¬D2 n A := by
  obtain ⟨S,hs,hn⟩ := H n m h
  obtain ⟨f,hf,he⟩ := red S hs
  intro ha
  exact hn (he ▸ dPull ha hf)
end RationalSeq
