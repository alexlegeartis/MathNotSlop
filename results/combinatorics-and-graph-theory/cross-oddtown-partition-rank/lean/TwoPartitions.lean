import Refinements
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

variable {α : Type*} [DecidableEq α]

theorem one_partition_unique {s : Finset (α)} (hs : s.Nonempty)
    (Q : Finpartition s) (hQ : Q.parts.card = 1) :
    Q = Finpartition.indiscrete hs.ne_empty := by
  obtain ⟨B,hB⟩ := card_eq_one.mp hQ
  have he : B=s := by simpa [hB] using Q.sup_parts
  exact Finpartition.ext (by simp [hB,he,Finpartition.indiscrete])

theorem one_partition_card {s : Finset (α)} (hs : s.Nonempty) :
    Fintype.card {Q : Finpartition s // Q.parts.card=1} = 1 := by
  classical
  let Q : Finpartition s := Finpartition.indiscrete hs.ne_empty
  have hQ : Q.parts.card=1 := by simp [Q,Finpartition.indiscrete]
  let q : {Q : Finpartition s // Q.parts.card=1} := ⟨Q,hQ⟩
  have : Unique {Q : Finpartition s // Q.parts.card=1} :=
    { default := q, uniq := fun Q' => Subtype.ext (one_partition_unique hs Q'.1 Q'.2) }
  exact Fintype.card_unique

theorem two_partition_other {s : Finset (α)} (Q : Finpartition s)
    (hQ : Q.parts.card=2) (a : α) (ha : a ∈ s) :
    Q.parts = {Q.part a, s \ Q.part a} := by
  classical
  let B := Q.part a
  have hB : B ∈ Q.parts := Q.part_mem.mpr ha
  have he : (Q.parts.erase B).card = 1 := by rw [card_erase_of_mem hB,hQ]
  obtain ⟨C,hC⟩ := card_eq_one.mp he
  have hparts : Q.parts = {B,C} := by
    rw [← insert_erase hB,hC]
  have hCmem : C ∈ Q.parts := by rw [hparts]; simp
  have hbne : B ≠ C := by
    intro heq
    have hh := Q.bot_notMem
    have hcc : C ∈ Q.parts.erase B := by rw [hC]; simp
    exact (mem_erase.mp hcc).1 heq.symm
  have hdis : Disjoint B C := Q.disjoint hB hCmem hbne
  have hu : B ∪ C = s := by
    have hh := Q.biUnion_parts
    rw [hparts] at hh
    simpa [hdis] using hh
  have hd : s \ B = C := by
    ext x
    rw [← hu, mem_sdiff,mem_union]
    have hn : x∈C → x∉B := fun hc hb => (disjoint_left.mp hdis) hb hc
    tauto
  rw [← hd] at hparts
  exact hparts

noncomputable def splitPartition {s T : Finset (α)} (hsub : T ⊆ s)
    (hne : T.Nonempty) (hpr : T ≠ s) : Finpartition s := by
  classical
  apply Finpartition.ofExistsUnique {T,s\T}
  · intro B hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact hsub
    · exact sdiff_subset
  · intro a ha
    by_cases h : a∈T
    · refine ⟨T,by simp [h],?_⟩
      intro U hu
      rcases hu with ⟨hu,hu'⟩
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with hU | hU
      · exact hU
      · rw [hU] at hu'
        exact False.elim ((mem_sdiff.mp hu').2 h)
    · refine ⟨s\T,by simp [ha,h],?_⟩
      intro U hu
      rcases hu with ⟨hu,hu'⟩
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with hU | hU
      · exact False.elim (h (hU ▸ hu'))
      · exact hU
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨Ne.symm hne.ne_empty,Ne.symm (sdiff_nonempty.mpr (fun hh => hpr (Subset.antisymm hsub hh))).ne_empty⟩

theorem splitPartition_parts {s T : Finset (α)} (hsub : T ⊆ s)
    (hne : T.Nonempty) (hpr : T ≠ s) :
    (splitPartition hsub hne hpr).parts = {T,s\T} := rfl

theorem splitPartition_card {s T : Finset (α)} (hsub : T ⊆ s)
    (hne : T.Nonempty) (hpr : T ≠ s) :
    (splitPartition hsub hne hpr).parts.card=2 := by
  rw [splitPartition_parts]
  apply card_pair
  intro he
  obtain ⟨a,ha⟩ := hne
  exact (mem_sdiff.mp (he ▸ ha)).2 ha

theorem anchorSubset {s : Finset (α)} (Q : Finpartition s)
    (hQ : Q.parts.card=2) (a : α) (ha : a∈s) :
    (Q.part a).erase a ∈ (s.erase a).powerset.erase (s.erase a) := by
  classical
  rw [mem_erase,mem_powerset]
  refine ⟨?_, erase_subset_erase a (Q.part_subset a)⟩
  intro he
  have hh : Q.part a = s := by
    rw [← insert_erase (Q.mem_part ha),he,insert_erase ha]
  have hempty : ∅ ∈ Q.parts := by rw [two_partition_other Q hQ a ha,hh,sdiff_self]; simp
  exact Q.empty_notMem_parts hempty

-- A two-block partition chooses the proper subset containing a distinguished point.
noncomputable def twoPartitionEquiv {s : Finset (α)} (a : α) (ha : a∈s) :
    {Q : Finpartition s // Q.parts.card=2} ≃ {T // T∈(s.erase a).powerset.erase (s.erase a)} := by
  classical
  let toFun' : {Q : Finpartition s // Q.parts.card=2} → {T // T∈(s.erase a).powerset.erase (s.erase a)} :=
    fun Q => ⟨(Q.1.part a).erase a,anchorSubset Q.1 Q.2 a ha⟩
  have sub (T : {T // T∈(s.erase a).powerset.erase (s.erase a)}) : insert a T.1 ⊆ s := by
    apply insert_subset ha
    exact (mem_powerset.mp (mem_erase.mp T.2).2).trans (erase_subset _ _)
  have notmem (T : {T // T∈(s.erase a).powerset.erase (s.erase a)}) : a∉T.1 := by
    intro h
    exact notMem_erase a s (mem_powerset.mp (mem_erase.mp T.2).2 h)
  have ne (T : {T // T∈(s.erase a).powerset.erase (s.erase a)}) : insert a T.1 ≠ s := by
    intro he
    have hh := congrArg (Finset.erase · a) he
    rw [erase_insert (notmem T)] at hh
    exact (mem_erase.mp T.2).1 hh
  let inv : {T // T∈(s.erase a).powerset.erase (s.erase a)} → {Q : Finpartition s // Q.parts.card=2} :=
    fun T => ⟨splitPartition (sub T) ⟨a,mem_insert_self _ _⟩ (ne T),
      splitPartition_card (sub T) _ _⟩
  refine ⟨toFun',inv,?_,?_⟩
  · intro Q
    apply Subtype.ext
    apply Finpartition.ext
    change {insert a ((Q.1.part a).erase a), s \ insert a ((Q.1.part a).erase a)} = Q.1.parts
    rw [insert_erase (Q.1.mem_part ha), two_partition_other Q.1 Q.2 a ha]
  · intro T
    apply Subtype.ext
    change ((inv T).1.part a).erase a = T.1
    have hh : (inv T).1.part a = insert a T.1 := (inv T).1.part_eq_of_mem (by
      change insert a T.1 ∈ {insert a T.1, s \ insert a T.1}
      exact mem_insert_self _ _) (mem_insert_self _ _)
    rw [hh,erase_insert (notmem T)]

theorem two_partition_card {s : Finset (α)} (hs : s.Nonempty) :
    Fintype.card {Q : Finpartition s // Q.parts.card=2} = 2^(s.card-1)-1 := by
  classical
  obtain ⟨a,ha⟩ := hs
  rw [Fintype.card_congr (twoPartitionEquiv a ha),Fintype.card_coe,
    card_erase_of_mem (mem_powerset.mpr (Subset.refl _)), card_powerset, card_erase_of_mem ha]

end CrossOddtown

