import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff
open Set
namespace ClauseAux
theorem compact_clauses {ι κ : Type*} (i j : κ → ι) (a b : κ → Bool)
    (hf : ∀ s : Finset κ, ∃ x : ι → Bool, ∀ k ∈ s, x (i k) = a k ∨ x (j k) = b k) :
    ∃ x : ι → Bool, ∀ k, x (i k) = a k ∨ x (j k) = b k := by
  let C : κ → Set (ι → Bool) := fun k => {x | x (i k) = a k ∨ x (j k) = b k}
  have hc : ∀ k, IsClosed (C k) := fun k =>
    (isClosed_eq (continuous_apply (i k)) (continuous_const (y := a k))).union
      (isClosed_eq (continuous_apply (j k)) (continuous_const (y := b k)))
  have h : ∀ s : Finset κ, (univ ∩ ⋂ k ∈ s, C k).Nonempty := by
    intro s
    obtain ⟨x,hx⟩ := hf s
    exact ⟨x, mem_univ _, mem_iInter₂.mpr hx⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty C hc h
  exact ⟨x,mem_iInter.mp hx⟩
end ClauseAux
