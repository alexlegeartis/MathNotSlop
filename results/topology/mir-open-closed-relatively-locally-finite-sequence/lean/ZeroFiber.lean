import Mapping
import Mathlib.Topology.Compactness.Compact
namespace Mir
open Set
theorem seq_noncompact_zero : ¬ IsCompact (seqMap ⁻¹' {Seq.lim}) := by
  classical
  intro hc
  let U := fun p : P => Basic p (core p) 0 []
  have hU : ∀ p, IsOpen (U p) := fun p => basic_open p _ _ _ (core_valid p) good_nil
  have hsub : seqMap ⁻¹' {Seq.lim} ⊆ ⋃ p, U p := by
    rintro (d|p) hx
    · exact False.elim (by simpa [seqMap] using hx)
    · exact mem_iUnion.mpr ⟨p,inr_basic.mpr rfl⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U hU hsub
  have all : ∀ p : P, p ∈ t := by
    intro p
    obtain ⟨q,hq⟩ := mem_iUnion.mp (ht (show Sum.inr p ∈ seqMap ⁻¹' {Seq.lim} from rfl))
    obtain ⟨hq',hmem⟩ := mem_iUnion.mp hq
    exact (inr_basic.mp hmem).symm ▸ hq'
  letI : Finite P := Set.finite_univ_iff.mp (t.finite_toSet.subset (fun p _ => all p))
  haveI : Finite (ℕ → Bool) := Finite.of_injective _ selected_branch_inj
  let g := fun n : ℕ => fun m : ℕ => decide (m=n)
  have hi : Function.Injective g := by
    intro i j eq
    simpa [g] using congrFun eq i
  exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) (Set.finite_univ_iff.mpr (Finite.of_injective g hi))
end Mir
