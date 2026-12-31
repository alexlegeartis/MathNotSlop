import Partitions
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

noncomputable def refIndex {k : ℕ} (P Q : Part k) : Finset (NB P) :=
  Finset.univ.filter (fun h => 2 ≤ (Q.part (rep h)).card)

theorem mem_refIndex {k : ℕ} (P Q : Part k) (h : NB P) :
    h ∈ refIndex P Q ↔ 2 ≤ (Q.part (rep h)).card := by simp [refIndex]

theorem refines_subset {k : ℕ} {P Q : Part k} (h : Q ≤ P) (a : Fin k) :
    Q.part a ⊆ P.part a :=
  fun b hb => (part_refines_iff Q P).mp h a b hb

theorem nRoles_sum {k : ℕ} (P : Part k) : nRoles P = ∑ h : NB P, h.1.card := by
  classical
  unfold nRoles
  rw [← Finset.sum_attach]
  rfl

theorem refIndex_top_unique {k : ℕ} (P Q : Part k) (hQP : Q ≤ P)
    (hfull : refIndex P Q = Finset.univ)
    (hb : bcount Q ≤ bcount P) (hn : bcount Q = bcount P → nRoles P ≤ nRoles Q) :
    Q = P := by
  classical
  have hh (h : NB P) : 2 ≤ (Q.part (rep h)).card := (mem_refIndex P Q h).mp (by rw [hfull]; exact mem_univ _)
  let g : NB P → NB Q := fun h =>
    ⟨Q.part (rep h), mem_filter.mpr ⟨Q.part_mem.mpr (mem_univ _), hh h⟩⟩
  have hsub (h : NB P) : (g h).1 ⊆ h.1 := by
    change Q.part (rep h) ⊆ h.1
    rw [← part_rep h]
    exact refines_subset hQP _
  have hgi : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    have ha : rep a ∈ a.1 := rep_mem a
    have hb' : rep a ∈ b.1 := hsub b (by rw [← hab]; exact Q.mem_part (mem_univ _))
    exact P.eq_of_mem_parts (nb_mem a) (nb_mem b) ha hb'
  have hc : bcount P ≤ bcount Q := by
    rw [← nb_card P, ← nb_card Q]
    exact Fintype.card_le_of_injective g hgi
  have hbc : bcount Q = bcount P := le_antisymm hb hc
  have hgs : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi, by rw [nb_card, nb_card, hbc]⟩ |>.2
  let E := Equiv.ofBijective g ⟨hgi,hgs⟩
  have hs : (∑ h : NB P, (g h).1.card) = nRoles Q := by
    rw [nRoles_sum]
    exact Fintype.sum_equiv E _ _ fun _ => rfl
  have hall (h : NB P) : (g h).1 = h.1 := by
    apply Finset.eq_of_subset_of_card_le (hsub h)
    by_contra hn'
    have hlt : (g h).1.card < h.1.card := by omega
    have hsum : (∑ j : NB P, (g j).1.card) < ∑ j : NB P, j.1.card :=
      Finset.sum_lt_sum (fun j _ => card_le_card (hsub j)) ⟨h,mem_univ _,hlt⟩
    rw [hs, ← nRoles_sum] at hsum
    exact (not_lt_of_ge (hn hbc)) hsum
  apply (part_eq_iff Q P).mpr
  intro a b
  constructor
  · intro hb; exact refines_subset hQP a hb
  · intro hm
    by_cases h : 2 ≤ (P.part a).card
    · let j : NB P := ⟨P.part a, mem_filter.mpr ⟨P.part_mem.mpr (mem_univ _),h⟩⟩
      have hj : Q.part (rep j) = P.part a := hall j
      have ha : a ∈ Q.part (rep j) := by rw [hj]; exact P.mem_part (mem_univ _)
      rw [part_eq_of_related ha, hj]
      exact hm
    · have hsingle := part_singleton P a h
      rw [hsingle, mem_singleton] at hm
      subst b
      exact Q.mem_part (mem_univ _)

-- Disjoint pools for all blocks; reserving a full pool for a singleton changes
-- only the fixed k-dependent constant. Its label is always zero in its pool.
noncomputable def blockLabel {k L : ℕ} (P : Part k)
    (x y : NB P → Fin (L+1)) (a : Fin k) : PB P × Fin (L+1) :=
  (pbPart P a, if h : 2 ≤ (P.part a).card then
    let B : NB P := ⟨P.part a, mem_filter.mpr ⟨P.part_mem.mpr (mem_univ a),h⟩⟩
    if a = rep B then x B else y B
    else 0)

noncomputable def poolTuple {k L m : ℕ} (P : Part k) (J : PB P × Fin (L+1) ↪ Fin m)
    (x y : NB P → Fin (L+1)) : Fin k → Fin m :=
  fun a => J (blockLabel P x y a)

theorem blockLabel_fst {k L : ℕ} (P : Part k) (x y : NB P → Fin (L+1)) (a : Fin k) :
    (blockLabel P x y a).1 = pbPart P a := rfl

theorem blockLabel_snd_large {k L : ℕ} {P : Part k} (x y : NB P → Fin (L+1))
    (h : NB P) (a : Fin k) (ha : P.part a = h.1) :
    (blockLabel P x y a).2 = if a = rep h then x h else y h := by
  classical
  have hlarge := nb_eq_of_part h a ha
  let B : NB P := ⟨P.part a, mem_filter.mpr ⟨P.part_mem.mpr (mem_univ a),hlarge⟩⟩
  have he : B = h := Subtype.ext ha
  unfold blockLabel
  simp only [dif_pos hlarge]
  change (if a = rep B then x B else y B) = _
  rw [he]

theorem pool_le_iff {k L m : ℕ} (P Q : Part k) (J : PB P × Fin (L+1) ↪ Fin m)
    (x y : NB P → Fin (L+1)) :
    Q ≤ equalityPart (poolTuple P J x y) ↔
      Q ≤ P ∧ ∀ h ∈ refIndex P Q, x h = y h := by
  classical
  rw [refines_equality_iff]
  constructor
  · intro H
    have hQP : Q ≤ P := by
      apply (part_refines_iff Q P).mpr
      intro a b hb
      have he := J.injective (H a b hb)
      have hep : P.part a = P.part b := congrArg (fun z : PB P × Fin (L+1) => z.1.1) he
      exact (P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)).mpr hep.symm
    refine ⟨hQP,?_⟩
    intro h hh
    have hlarge := (mem_refIndex P Q h).mp hh
    obtain ⟨b,hb,hne⟩ : ∃ b ∈ Q.part (rep h), b ≠ rep h := by
      by_contra H'
      push Not at H'
      have hs : Q.part (rep h) ⊆ {rep h} := by
        intro z hz
        exact mem_singleton.mpr (H' z hz)
      have hc := card_le_card hs
      simp only [card_singleton] at hc
      omega
    have hp : P.part b = h.1 := by
      rw [part_eq_of_related (refines_subset hQP _ hb), part_rep h]
    have he := congrArg Prod.snd (J.injective (H (rep h) b hb))
    change (blockLabel P x y (rep h)).2 = (blockLabel P x y b).2 at he
    rw [blockLabel_snd_large x y h _ (part_rep h), blockLabel_snd_large x y h _ hp] at he
    simpa [hne] using he
  · rintro ⟨hQP,H⟩ a b hb
    have hP := refines_subset hQP _ hb
    have he : P.part b = P.part a := part_eq_of_related hP
    apply congrArg J
    apply Prod.ext
    · exact Subtype.ext he.symm
    · by_cases h : 2 ≤ (P.part a).card
      · let B : NB P := ⟨P.part a, mem_filter.mpr ⟨P.part_mem.mpr (mem_univ _),h⟩⟩
        rw [blockLabel_snd_large x y B a rfl, blockLabel_snd_large x y B b he]
        by_cases ha : a = rep B <;> by_cases hb' : b = rep B
        · simp [ha,hb']
        · have hs : ({a,b} : Finset (Fin k)) ⊆ Q.part a := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with hza | hzb
            · rw [hza]; exact Q.mem_part (mem_univ _)
            · rwa [hzb]
          have hc := card_le_card hs
          rw [card_pair (by intro hab; exact hb' (hab ▸ ha))] at hc
          have hr : B ∈ refIndex P Q := (mem_refIndex _ _ _).mpr (ha ▸ hc)
          simp [ha,hb',H B hr]
        · have hs : ({a,b} : Finset (Fin k)) ⊆ Q.part a := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with hza | hzb
            · rw [hza]; exact Q.mem_part (mem_univ _)
            · rwa [hzb]
          have hc := card_le_card hs
          rw [card_pair (by intro hab; exact ha (hab.symm ▸ hb'))] at hc
          have hr : B ∈ refIndex P Q := (mem_refIndex _ _ _).mpr (hb' ▸ (part_eq_of_related hb).symm ▸ hc)
          simp [ha,hb',H B hr]
        · simp [ha,hb']
      · have hb'' : ¬2 ≤ (P.part b).card := by rwa [he]
        simp [blockLabel,h,hb'']

end CrossOddtown

