import Core
open Finset
namespace Pouzet

noncomputable def flat {n : ℕ} (S : Finset (Fin n)) : FD n :=
  ⟨insert ∅ (S.image fun i => ({i} : B n)), by
    classical
    intro X hx Y hy
    simp only [mem_insert, mem_image] at hx ⊢
    rcases hx with rfl | ⟨i,hi,rfl⟩
    · exact Or.inl (subset_empty.mp hy)
    · rw [subset_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨i,hi,rfl⟩⟩

theorem flat_rank {n} (S : Finset (Fin n)) : rank (flat S) = S.card + 1 := by
  classical
  have hn : (∅ : B n) ∉ S.image (fun i => ({i} : B n)) := by simp
  unfold flat
  simp only [rank, card_insert_of_notMem hn, card_image_of_injective S singleton_injective]

theorem flat_le {n} (S T : Finset (Fin n)) : flat S ≤ flat T ↔ S ⊆ T := by
  classical
  change insert ∅ (S.image _) ⊆ insert ∅ (T.image _) ↔ S ⊆ T
  simp only [insert_subset_iff, mem_insert, true_or, true_and, image_subset_iff]
  constructor
  · intro h i hi
    have H := h i hi
    simpa using H
  · intro h
    intro i hi
    exact Or.inr (mem_image_of_mem _ (h hi))

theorem flat_inj {n} : Function.Injective (@flat n) := by
  intro S T he
  exact Subset.antisymm ((flat_le S T).mp he.le) ((flat_le T S).mp he.ge)

theorem flat_small {n} (I : FD n) (hp : 0 < rank I) (h : rank I ≤ 3) :
    ∃ S : Finset (Fin n), I = flat S := by
  classical
  have zero_mem : (∅ : B n) ∈ I.val := by
    obtain ⟨X,hX⟩ := card_pos.mp hp
    exact I.property X hX ∅ (empty_subset _)
  have hc : ∀ X ∈ I.val, X.card ≤ 1 := by
    intro X hx
    have hs : X.powerset ⊆ I.val := fun Y hy => I.property X hx Y (mem_powerset.mp hy)
    have H := card_le_card hs
    rw [card_powerset] at H
    by_contra hn
    have hn' : 2 ≤ X.card := by omega
    have b : 2^2 ≤ 2^X.card := Nat.pow_le_pow_right (by decide) hn'
    change I.val.card ≤ 3 at h
    omega
  let S := univ.filter (fun i : Fin n => ({i} : B n) ∈ I.val)
  refine ⟨S,Subtype.ext ?_⟩
  ext X
  change X ∈ I.val ↔ X ∈ insert ∅ (S.image fun i => ({i} : B n))
  simp only [mem_insert,mem_image]
  constructor
  · intro hx
    have H := hc X hx
    by_cases hz : X.card = 0
    · exact Or.inl (card_eq_zero.mp hz)
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : X.card=1)
      exact Or.inr ⟨i, by simp [S,hx],rfl⟩
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact zero_mem
    · exact (mem_filter.mp hi).2

noncomputable def colorClass {n} (i : Fin n) : FD n := flat {i}

theorem color_rank {n} (i : Fin n) : rank (colorClass i) = 2 := by
  classical simp [colorClass,flat_rank]

theorem color_inj {n} : Function.Injective (@colorClass n) :=
  fun i j h => singleton_injective (flat_inj h)

theorem color_exists {n} (I : FD n) (h : rank I = 2) : ∃ i, I = colorClass i := by
  classical
  obtain ⟨S,rfl⟩ := flat_small I (by omega) (by omega)
  rw [flat_rank] at h
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : S.card=1)
  exact ⟨i,rfl⟩

theorem flat_of_rank4 {n} (I : FD n) (i j k : Fin n)
    (hi : colorClass i ≤ I) (hj : colorClass j ≤ I) (hk : colorClass k ≤ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hr : rank I = 4) :
    I = flat {i,j,k} := by
  classical
  have h : flat ({i,j,k} : Finset (Fin n)) ≤ I := by
    rw [le_def]
    intro X hx
    change X ∈ insert ∅ (({i,j,k}:Finset (Fin n)).image fun a => ({a}:B n)) at hx
    simp only [mem_insert,mem_image,mem_singleton] at hx
    rcases hx with rfl | ⟨a,(rfl|rfl|rfl),rfl⟩
    · exact hi (by simp [colorClass,flat])
    · exact hi (by simp [colorClass,flat])
    · exact hj (by simp [colorClass,flat])
    · exact hk (by simp [colorClass,flat])
  apply Subtype.ext
  exact (eq_of_subset_of_card_le h (by change rank I ≤ rank (flat {i,j,k}); rw [hr,flat_rank]; simp [hij,hik,hjk])).symm
end Pouzet
