import TwoPartitions
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

variable {α : Type*} [DecidableEq α]

noncomputable def fromAnchor {s A : Finset α} (ha : A.Nonempty) (hsub : A⊆s) : Finpartition s := by
  classical
  by_cases he : A=s
  · exact Finpartition.indiscrete (he ▸ ha.ne_empty)
  · exact splitPartition hsub ha he

theorem fromAnchor_parts {s A : Finset α} (ha : A.Nonempty) (hsub : A⊆s) :
    (fromAnchor ha hsub).parts = if A=s then {s} else {A,s\A} := by
  classical
  unfold fromAnchor
  split_ifs with h
  · simp [Finpartition.indiscrete]
  · rfl

theorem fromAnchor_anchor {s A : Finset α} (ha : A.Nonempty) (hsub : A⊆s)
    (a : α) (h : a∈A) : (fromAnchor ha hsub).part a = A := by
  apply Finpartition.part_eq_of_mem _ _ h
  rw [fromAnchor_parts]
  split_ifs with he <;> simp [he]

theorem fromAnchor_card_le {s A : Finset α} (ha : A.Nonempty) (hsub : A⊆s) :
    (fromAnchor ha hsub).parts.card ≤ 2 := by
  rw [fromAnchor_parts]
  split_ifs
  · simp
  · exact (card_insert_le _ _).trans (by simp)

theorem determined_by_anchor {s : Finset α} (R : Finpartition s) (hR : R.parts.card≤2)
    (a : α) (ha : a∈s) :
    fromAnchor (R.part_nonempty.mpr ha) (R.part_subset a) = R := by
  apply Finpartition.ext
  rw [fromAnchor_parts]
  split_ifs with he
  · have hs : s∈R.parts := by simpa only [he] using R.part_mem.mpr ha
    symm
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hs, fun B hB => ?_⟩
    obtain ⟨b,hb⟩ := R.nonempty_of_mem_parts hB
    exact R.eq_of_mem_parts hB hs hb (R.le hB hb)
  · have hp : 0 < R.parts.card := card_pos.mpr (R.parts_nonempty (nonempty_iff_ne_empty.mp ⟨a,ha⟩))
    have htwo : R.parts.card=2 := by
      by_contra hn
      have h1 : R.parts.card=1 := by omega
      have heq := one_partition_unique ⟨a,ha⟩ R h1
      have hpart : R.part a=s := R.part_eq_of_mem (by simp [heq,Finpartition.indiscrete]) ha
      exact he hpart
    exact (two_partition_other R htwo a ha).symm

def CoarseTwo {s : Finset α} (Q : Finpartition s) :=
  {R : Finpartition s // Q≤R ∧ R.parts.card≤2}

noncomputable instance {s : Finset α} (Q : Finpartition s) : Fintype (CoarseTwo Q) := by
  classical
  exact Subtype.fintype _

theorem qblock_mem_union_iff {s : Finset α} (Q : Finpartition s)
    (T : Finset (Finset α)) (hT : T⊆Q.parts) {B : Finset α} (hB : B∈Q.parts)
    {a : α} (ha : a∈B) :
    a∈T.biUnion id ↔ B∈T := by
  simp only [mem_biUnion,id_eq]
  constructor
  · rintro ⟨C,hC,hac⟩
    have he := Q.eq_of_mem_parts (hT hC) hB hac ha
    rwa [← he]
  · intro h
    exact ⟨B,h,ha⟩

theorem union_blocks_subset {s : Finset α} (Q : Finpartition s)
    (T : Finset (Finset α)) (hT : T⊆Q.parts) : T.biUnion id ⊆ s := by
  intro a ha
  obtain ⟨B,hB,haB⟩ := mem_biUnion.mp ha
  exact Q.le (hT hB) haB

theorem coarse_anchor_union {s : Finset α} (Q R : Finpartition s) (hQR : Q≤R)
    (a : α) (ha : a∈s) :
    (Q.parts.filter (fun B => B⊆R.part a)).biUnion id = R.part a := by
  ext x
  simp only [mem_biUnion, mem_filter, id_eq]
  constructor
  · rintro ⟨B,⟨hB,hsub⟩,hx⟩
    exact hsub hx
  · intro hx
    obtain ⟨C,hC,hsub⟩ := hQR (Q.part_mem.mpr (R.part_subset a hx))
    have hc : x∈C := hsub (Q.mem_part (R.part_subset a hx))
    have he : C=R.part a := R.eq_of_mem_parts hC (R.part_mem.mpr ha) hc hx
    exact ⟨Q.part x,⟨Q.part_mem.mpr (R.part_subset a hx),he ▸ hsub⟩,Q.mem_part (R.part_subset a hx)⟩

theorem q_anchor_sub {s : Finset α} (Q R : Finpartition s) (hQR : Q≤R)
    (a : α) (ha : a∈s) : Q.part a ⊆ R.part a := by
  obtain ⟨C,hC,hsub⟩ := hQR (Q.part_mem.mpr ha)
  have he : C=R.part a := R.eq_of_mem_parts hC (R.part_mem.mpr ha) (hsub (Q.mem_part ha)) (R.mem_part ha)
  exact he ▸ hsub

theorem coarsening_fromUnion {s : Finset α} (Q : Finpartition s) (T : Finset (Finset α)) (hT : T⊆Q.parts)
    (hn : (T.biUnion id).Nonempty) : Q ≤ fromAnchor hn (union_blocks_subset Q T hT) := by
  classical
  intro B hB
  have he := fromAnchor_parts hn (union_blocks_subset Q T hT)
  by_cases h : T.biUnion id=s
  · rw [if_pos h] at he
    exact ⟨s,by rw [he]; simp,Q.le hB⟩
  · rw [if_neg h] at he
    by_cases hBT : B∈T
    · exact ⟨T.biUnion id,by rw [he]; simp, fun a ha => (qblock_mem_union_iff Q T hT hB ha).mpr hBT⟩
    · refine ⟨s\T.biUnion id,by rw [he]; simp,?_⟩
      intro a ha
      exact mem_sdiff.mpr ⟨Q.le hB ha,fun hh => hBT ((qblock_mem_union_iff Q T hT hB ha).mp hh)⟩

noncomputable def coarseTwoEquiv {s : Finset α} (Q : Finpartition s) (a : α) (ha : a∈s) :
    CoarseTwo Q ≃ {T // T∈(Q.parts.erase (Q.part a)).powerset} := by
  classical
  let B := Q.part a
  have hB : B∈Q.parts := Q.part_mem.mpr ha
  let Tof (R : CoarseTwo Q) := (Q.parts.filter (fun C => C⊆R.1.part a)).erase B
  have hTof (R : CoarseTwo Q) : Tof R ∈ (Q.parts.erase B).powerset := by
    apply mem_powerset.mpr
    apply erase_subset_erase
    exact filter_subset _ _
  let S (T : {T // T∈(Q.parts.erase B).powerset}) := insert B T.1
  have hS (T : {T // T∈(Q.parts.erase B).powerset}) : S T ⊆ Q.parts :=
    insert_subset hB ((mem_powerset.mp T.2).trans (erase_subset _ _))
  have haS (T : {T // T∈(Q.parts.erase B).powerset}) : a∈(S T).biUnion id :=
    mem_biUnion.mpr ⟨B,mem_insert_self _ _,Q.mem_part ha⟩
  let inv (T : {T // T∈(Q.parts.erase B).powerset}) : CoarseTwo Q :=
    ⟨fromAnchor ⟨a,haS T⟩ (union_blocks_subset Q (S T) (hS T)),
      coarsening_fromUnion Q (S T) (hS T) ⟨a,haS T⟩, fromAnchor_card_le _ _⟩
  refine ⟨fun R => ⟨Tof R,hTof R⟩,inv,?_,?_⟩
  · intro R
    apply Subtype.ext
    have hh : S ⟨Tof R,hTof R⟩ = Q.parts.filter (fun C => C⊆R.1.part a) :=
      insert_erase (mem_filter.mpr ⟨hB,q_anchor_sub Q R.1 R.2.1 a ha⟩)
    have hU : (S ⟨Tof R,hTof R⟩).biUnion id = R.1.part a := by
      rw [hh,coarse_anchor_union Q R.1 R.2.1 a ha]
    have hanchor : (inv ⟨Tof R,hTof R⟩).1.part a = R.1.part a := by
      rw [← hU]
      exact fromAnchor_anchor _ _ _ (haS _)
    have hdet := determined_by_anchor (inv ⟨Tof R,hTof R⟩).1 (inv _).2.2 a ha
    have hdet' := determined_by_anchor R.1 R.2.2 a ha
    -- Their anchored parts coincide, hence the two canonical partitions coincide.
    calc
      (inv ⟨Tof R,hTof R⟩).1 = fromAnchor _ _ := hdet.symm
      _ = fromAnchor (R.1.part_nonempty.mpr ha) (R.1.part_subset a) := by
        congr 1
      _ = R.1 := hdet'
  · intro T
    apply Subtype.ext
    have hanchor : (inv T).1.part a = (S T).biUnion id :=
      fromAnchor_anchor _ _ _ (haS T)
    have hh : Q.parts.filter (fun C => C⊆(S T).biUnion id) = S T := by
      ext C
      simp only [mem_filter]
      constructor
      · rintro ⟨hC,hsub⟩
        obtain ⟨b,hb⟩ := Q.nonempty_of_mem_parts hC
        exact (qblock_mem_union_iff Q _ (hS T) hC hb).mp (hsub hb)
      · intro hC
        exact ⟨hS T hC, fun b hb => (qblock_mem_union_iff Q _ (hS T) (hS T hC) hb).mpr hC⟩
    change Tof (inv T) = T.1
    unfold Tof
    rw [hanchor,hh]
    have hn : B∉T.1 := fun hb => notMem_erase B Q.parts (mem_powerset.mp T.2 hb)
    exact erase_insert hn

theorem coarseTwo_card {s : Finset α} (Q : Finpartition s) (hs : s.Nonempty) :
    Fintype.card (CoarseTwo Q) = 2^(Q.parts.card-1) := by
  classical
  obtain ⟨a,ha⟩ := hs
  rw [Fintype.card_congr (coarseTwoEquiv Q a ha), Fintype.card_coe,
    card_powerset, card_erase_of_mem (Q.part_mem.mpr ha)]

end CrossOddtown

