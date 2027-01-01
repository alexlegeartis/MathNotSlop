import Mathlib.Topology.Homeomorph.Defs
open Set
namespace Fair
theorem transfer {X C : Type*} [TopologicalSpace X] (h : X ≃ₜ X)
    (T U : C → Set X) (F : C → C → Set X)
    (image : ∀ i, h '' T i = U i)
    (cover : ∀ x, ∃ i, x ∈ T i)
    (meet : ∀ i j, i ≠ j → T i ∩ T j = F i j) :
    (∀ y, ∃ i, y ∈ U i) ∧ (∀ i j, i ≠ j → U i ∩ U j = h '' F i j) := by
  constructor
  · intro y
    obtain ⟨i,hi⟩ := cover (h.symm y)
    exact ⟨i,by rw [← image i]; exact ⟨_,hi,h.apply_symm_apply y⟩⟩
  · intro i j e
    rw [← image i,← image j,← Set.image_inter h.injective,meet i j e]
end Fair
