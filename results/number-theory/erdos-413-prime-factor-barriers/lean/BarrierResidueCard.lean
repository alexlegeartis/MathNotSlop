import BarrierVectorCRT
open scoped BigOperators
namespace OSP.Erdos413

theorem marked_residues_card {J : Type*} [Fintype J] (label : ℕ → Option J)
    (rep : J → ℕ) (q : ℕ) (hrep : ∀ j, rep j < q)
    (code : ∀ r j, label r = some j ↔ r = rep j) :
    ((Finset.range q).filter (fun r => (label r).isSome)).card = Fintype.card J := by
  classical
  have hh : (Finset.range q).filter (fun r => (label r).isSome) = Finset.univ.image rep := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr,hs⟩
      cases h : label r with
      | none => simp [h] at hs
      | some j => exact ⟨j, ((code r j).mp h).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨hrep j, by simp [(code (rep j) j).2 rfl]⟩
  rw [hh, Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa [Option.some.injEq] using (((code (rep i) i).2 rfl).symm.trans ((code (rep i) j).2 h))

#print axioms marked_residues_card
end OSP.Erdos413
