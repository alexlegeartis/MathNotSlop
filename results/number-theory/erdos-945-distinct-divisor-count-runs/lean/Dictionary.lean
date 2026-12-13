import Labels
open Finset
open scoped BigOperators
namespace Erdos945

theorem choose_labels (k : ℕ) (D : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ i, 0 < b i) (hD : k ≤ D.card) :
    ∃ v : ℕ → ℕ, (∀ i < k, v i ∈ D) ∧
      Set.InjOn (fun i => b i * v i) (range k : Finset ℕ) := by
  induction k with
  | zero =>
      refine ⟨fun _ => 0, by simp, ?_⟩
      simp
  | succ k ih =>
      obtain ⟨v,hv,hinj⟩ := ih (by omega)
      let used := (range k).image (fun i => b i * v i)
      let poss := D.image (b k * ·)
      have hd : poss.card = D.card :=
        card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left (hb k) h)
      have hu : used.card ≤ k := card_image_le.trans (card_range _).le
      have hns : ¬ poss ⊆ used := by
        intro h
        have := card_le_card h
        omega
      obtain ⟨q,hq,hnq⟩ := not_subset.1 hns
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
      let g (i : ℕ) := if i = k then w else v i
      refine ⟨g, ?_, ?_⟩
      · intro i hi
        by_cases h : i=k
        · simpa [g,h] using hw
        · simpa [g,h] using hv i (by omega)
      have notMem (i : ℕ) (hi : i < k) : b k*w ≠ b i*v i := by
        intro he
        exact hnq (mem_image.2 ⟨i,mem_range.2 hi,he.symm⟩)
      intro i hi j hj he
      have hi' := mem_range.1 hi
      have hj' := mem_range.1 hj
      by_cases h₁ : i=k <;> by_cases h₂ : j=k
      · omega
      · subst i
        exact False.elim (notMem j (by omega) (by simpa [g,h₂] using he))
      · subst j
        exact False.elim (notMem i (by omega) (by simpa [g,h₁] using he.symm))
      · exact hinj (mem_range.2 (by omega)) (mem_range.2 (by omega)) (by simpa [g,h₁,h₂] using he)

#print axioms choose_labels
end Erdos945
