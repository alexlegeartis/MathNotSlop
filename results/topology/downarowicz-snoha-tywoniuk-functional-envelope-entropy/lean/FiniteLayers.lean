-- Internal suggested lemma by cooperating VI role, adapted and checked
-- in the same private development.
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.AtTopBot.Basic
open Set Filter
namespace DST
lemma finite_layers_compact {X : Type*} [TopologicalSpace X] (x : X) (K : ℕ → Set X)
    (hf : ∀ n, (K n).Finite)
    (ht : ∀ V : Set X, IsOpen V → x ∈ V → ∀ᶠ n in atTop, K n ⊆ V) :
    IsCompact (insert x (⋃ n, K n)) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hu hcov
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (mem_insert _ _))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht (U i) (hu i) hi)
  have hh : (⋃ n ∈ Finset.range N, K n).Finite :=
    (Finset.range N).finite_toSet.biUnion (fun n _ => hf n)
  have sub : (⋃ n ∈ Finset.range N, K n) ⊆ ⋃ j, U j := by
    intro y hy
    obtain ⟨n,_,h⟩ := mem_iUnion₂.mp hy
    exact hcov (Or.inr (mem_iUnion.mpr ⟨n,h⟩))
  obtain ⟨s,hs⟩ := hh.isCompact.elim_finite_subcover U hu sub
  refine ⟨insert i s,?_⟩
  rintro y (rfl|hy)
  · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,hi⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  rcases lt_or_ge n N with h|h
  · obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (hs (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr h,hn⟩))
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hj,hj'⟩
  · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,hN n h hn⟩

#print axioms finite_layers_compact
end DST
