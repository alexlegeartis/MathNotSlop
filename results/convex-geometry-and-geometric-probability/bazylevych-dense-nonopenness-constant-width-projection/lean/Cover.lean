import Mathlib.Topology.Connected.Basic
namespace Baz
open Set
lemma cover_path {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {s : Set X} (hs : IsPreconnected s) (U : ι → Set X)
    (hc : ∀ i, IsClosed (U i)) (cov : ∀ x ∈ s, ∃ i, x ∈ U i)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    Relation.ReflTransGen (fun x y => x ∈ s ∧ y ∈ s ∧ ∃ i, x ∈ U i ∧ y ∈ U i) a b := by
  classical
  let R := fun x y => x ∈ s ∧ y ∈ s ∧ ∃ i, x ∈ U i ∧ y ∈ U i
  let P := fun i => ∃ x ∈ U i, Relation.ReflTransGen R a x
  let V := fun p : ι → Prop => ⋃ i : {i // p i}, U i.val
  have closed : ∀ p, IsClosed (V p) := fun _ => isClosed_iUnion_of_finite (fun i => hc i.val)
  have extend : ∀ i, P i → ∀ y ∈ s, y ∈ U i → Relation.ReflTransGen R a y := by
    rintro i ⟨x, hx, path⟩ y hy hiy
    have hxs : x ∈ s := by
      cases path with
      | refl => exact ha
      | tail _ h => exact h.2.1
    exact path.tail ⟨hxs, hy, i, hx, hiy⟩
  change Relation.ReflTransGen R a b
  by_contra hn
  let N := fun i => ¬ P i
  have sub : s ⊆ V P ∪ V N := by
    intro x h
    obtain ⟨i, hi⟩ := cov x h
    by_cases hp : P i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hp⟩, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hp⟩, hi⟩)
  obtain ⟨i, hi⟩ := cov a ha
  obtain ⟨j, hj⟩ := cov b hb
  have pi : P i := ⟨a, hi, .refl⟩
  have nj : N j := fun h => hn (extend j h b hb hj)
  obtain ⟨z, hz, hz₁, hz₂⟩ := isPreconnected_closed_iff.mp hs _ _ (closed P) (closed N) sub
    ⟨a, ha, mem_iUnion.mpr ⟨⟨i,pi⟩, hi⟩⟩ ⟨b, hb, mem_iUnion.mpr ⟨⟨j,nj⟩, hj⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz₁
  obtain ⟨l, hl⟩ := mem_iUnion.mp hz₂
  exact l.property ⟨z, hl, extend k.val k.property z hz hk⟩
end Baz
