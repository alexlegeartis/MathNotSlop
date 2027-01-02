import Perturb
namespace GreedyCut
open Set Filter
open scoped Topology
theorem nonzero_edge {n : ℕ} {v : Fin n→Pt} (hv : proper v) (i : Fin n) : eVec v i≠0 :=
  sub_ne_zero.mpr (Ne.symm (hv i))
theorem improve_unpinned {n : ℕ} {v : Fin n→Pt} (hv : proper v)
    {a : ℝ} {i j : Fin n} {s t : ℝ} (h : admissible v a i j s t) (hn : ¬pinned s t) :
    ∃ s' t',admissible v a i j s' t' ∧
      lenSq (edge v i s) (edge v j t)<lenSq (edge v i s') (edge v j t') := by
  have hs : s∈Ioo 0 1 := ⟨lt_of_le_of_ne h.2.1.1 (fun e=>hn (Or.inl e.symm)),lt_of_le_of_ne h.2.1.2 (fun e=>hn (Or.inr (Or.inl e)))⟩
  have ht : t∈Ioo 0 1 := ⟨lt_of_le_of_ne h.2.2.1.1 (fun e=>hn (Or.inr (Or.inr (Or.inl e.symm)))),lt_of_le_of_ne h.2.2.1.2 (fun e=>hn (Or.inr (Or.inr (Or.inr e))))⟩
  obtain ⟨s',hs',t',ht',hA,hL⟩ := local_improve (cap2 v i j 0 0) (v i) (v j) (eVec v i) (eVec v j)
    (nonzero_edge hv i) (nonzero_edge hv j) hs ht
  have E : cap2 v i j s' t'=cap2 v i j s t := by
    rw [cap_bilin v i j s' t',cap_bilin v i j s t]
    exact hA
  refine ⟨s',t',⟨h.1,⟨hs'.1.le,hs'.2.le⟩,⟨ht'.1.le,ht'.2.le⟩,?_⟩,?_⟩
  · rw [E]; exact h.2.2.2
  · rw [len_formula,len_formula]; exact hL
def pairFeas {n : ℕ} (v : Fin n→Pt) (a : ℝ) (i j : Fin n) : Set (ℝ×ℝ) :=
  (Icc 0 1 ×ˢ Icc 0 1) ∩ ({z|cap2 v i j z.1 z.2=a} ∪ {z|cap2 v i j z.1 z.2=polygon2 v-a})
theorem pair_compact {n : ℕ} (v : Fin n→Pt) (a : ℝ) (i j : Fin n) :
    IsCompact (pairFeas v a i j) := by
  unfold pairFeas
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq (cap_cont v i j) continuous_const).union
      (isClosed_eq (cap_cont v i j) continuous_const))
theorem pair_mem {n : ℕ} {v : Fin n→Pt} {a : ℝ} {i j : Fin n} {s t : ℝ} (hij : i<j) :
    (s,t)∈pairFeas v a i j ↔ admissible v a i j s t := by
  unfold pairFeas admissible
  simp [hij,and_assoc,and_left_comm,and_comm]
theorem pair_dom {n : ℕ} {v : Fin n→Pt} (hv : proper v)
    {a : ℝ} {i j : Fin n} {s t : ℝ} (h : admissible v a i j s t) :
    ∃ s' t',admissible v a i j s' t' ∧ pinned s' t' ∧
      lenSq (edge v i s) (edge v j t)≤lenSq (edge v i s') (edge v j t') := by
  have hm := (pair_mem h.1).mpr h
  obtain ⟨z,hz,H⟩ := (pair_compact v a i j).exists_isMaxOn ⟨(s,t),hm⟩ (len_cont v i j).continuousOn
  have ha : admissible v a i j z.1 z.2 := (pair_mem h.1).mp (by simpa using hz)
  have hp : pinned z.1 z.2 := by
    by_contra hn
    obtain ⟨x,y,hxy,hle⟩:=improve_unpinned hv ha hn
    exact (not_lt_of_ge (H ((pair_mem h.1).mpr hxy))) hle
  exact ⟨z.1,z.2,ha,hp,H hm⟩
theorem vertex_bound {n : ℕ} {v : Fin n→Pt} (hv : proper v) {a B : ℝ}
    (H : ∀ i j s t, admissible v a i j s t → pinned s t → lenSq (edge v i s) (edge v j t)≤B)
    {i j : Fin n} {s t : ℝ} (h : admissible v a i j s t) :
    lenSq (edge v i s) (edge v j t)≤B := by
  obtain ⟨s',t',ha,hp,hL⟩:=pair_dom hv h
  exact hL.trans (H i j s' t' ha hp)
theorem bound_eq_pinned {n : ℕ} {v : Fin n→Pt} (hv : proper v) {a B : ℝ}
    (H : ∀ i j s t, admissible v a i j s t → pinned s t → lenSq (edge v i s) (edge v j t)≤B)
    {i j : Fin n} {s t : ℝ} (h : admissible v a i j s t)
    (he : lenSq (edge v i s) (edge v j t)=B) : pinned s t := by
  by_contra hn
  obtain ⟨s',t',h',hl⟩:=improve_unpinned hv h hn
  exact (not_lt_of_ge (vertex_bound hv H h')) (he ▸ hl)
def isLongest {n : ℕ} (v : Fin n→Pt) (a : ℝ) (i j : Fin n) (s t : ℝ) : Prop :=
  admissible v a i j s t ∧ ∀ i' j' s' t', admissible v a i' j' s' t' →
    lenSq (edge v i' s') (edge v j' t')≤lenSq (edge v i s) (edge v j t)
theorem longest_pinned {n : ℕ} {v : Fin n→Pt} (hv : proper v)
    {a : ℝ} {i j : Fin n} {s t : ℝ} (h : isLongest v a i j s t) : pinned s t := by
  by_contra hn
  obtain ⟨s',t',h',hl⟩:=improve_unpinned hv h.1 hn
  exact (not_lt_of_ge (h.2 i j s' t' h')) hl
def allValues {n : ℕ} (v : Fin n→Pt) (a : ℝ) : Set ℝ :=
  ⋃ i : Fin n, ⋃ j : Fin n,
    if i<j then (fun z : ℝ×ℝ=>lenSq (edge v i z.1) (edge v j z.2)) '' pairFeas v a i j else ∅
theorem allValues_compact {n : ℕ} (v : Fin n→Pt) (a : ℝ) :
    IsCompact (allValues v a) := by
  unfold allValues
  apply isCompact_iUnion
  intro i
  apply isCompact_iUnion
  intro j
  split_ifs
  · exact (pair_compact v a i j).image (len_cont v i j)
  · exact isCompact_empty
theorem value_iff {n : ℕ} {v : Fin n→Pt} {a z : ℝ} :
    z∈allValues v a ↔ ∃ i j s t,admissible v a i j s t ∧ lenSq (edge v i s) (edge v j t)=z := by
  constructor
  · intro h
    obtain ⟨i,j,h⟩:=mem_iUnion₂.mp h
    split_ifs at h with hij
    · obtain ⟨⟨s,t⟩,hm,he⟩:=h
      exact ⟨i,j,s,t,(pair_mem hij).mp hm,he⟩
    · simp at h
  · rintro ⟨i,j,s,t,h,he⟩
    refine mem_iUnion₂.mpr ⟨i,j,?_⟩
    rw [if_pos h.1]
    exact ⟨(s,t),(pair_mem h.1).mpr h,he⟩
theorem longest_exists {n : ℕ} {v : Fin n→Pt} {a : ℝ}
    (hne : ∃ i j s t, admissible v a i j s t) :
    ∃ i j s t,isLongest v a i j s t := by
  obtain ⟨i,j,s,t,h⟩:=hne
  have hn : (allValues v a).Nonempty := ⟨_,value_iff.mpr ⟨i,j,s,t,h,rfl⟩⟩
  obtain ⟨z,hz,H⟩:=(allValues_compact v a).exists_isMaxOn hn continuous_id.continuousOn
  obtain ⟨i',j',s',t',ha,he⟩:=value_iff.mp hz
  refine ⟨i',j',s',t',ha,?_⟩
  intro i j s t hp
  rw [he]
  exact H (value_iff.mpr ⟨i,j,s,t,hp,rfl⟩)
end GreedyCut
