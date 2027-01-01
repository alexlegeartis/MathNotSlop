module
public import Components

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

def Hard (G : SimpleGraph V) (U : Finset V) : Prop :=
  Hub G U ∧ ∀ D, CD G D → U.card < D.card

theorem cd_univ (hG : G.Connected) : CD G (univ : Finset V) :=
  ⟨whole_conn hG,fun x hx=>False.elim (hx (mem_univ _))⟩

theorem hard_proper (hG : G.Connected) {U : Finset V} (h : Hard G U) :
    Outside U ≠ ∅ := by
  intro hempty
  have heq : U = univ := by
    ext x
    simp only [mem_univ,iff_true]
    by_contra hu
    have := (mem_outside (U:=U)).mpr hu
    simpa [hempty] using this
  have hh := h.2 univ (cd_univ hG)
  rw [heq] at hh
  omega

theorem hub_cd_add_one (hG : G.Connected) {U : Finset V} (hH : Hub G U) :
    ∃ D, CD G D ∧ D.card ≤ U.card+1 := by
  classical
  by_cases hn : (Outside U).Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨D,hD,hbound⟩ := cd_from_frontier hG (baseStar_conn (G:=G) (U:=U) (v:=v))
    have hsub := card_le_card (base_cover_front hH (mem_outside.mp hv))
    have hcard := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
    have hU := outside_card U
    simp only [card_singleton] at hcard
    exact ⟨D,hD,by omega⟩
  · have heq : U = univ := by
      ext x
      simp only [mem_univ,iff_true]
      by_contra hh
      exact hn ⟨x,mem_outside.mpr hh⟩
    exact ⟨univ,cd_univ hG,by simp [heq]⟩

theorem hard_minimum (hG : G.Connected) {U W : Finset V} (h : Hard G U) (hW : Hub G W) :
    U.card ≤ W.card := by
  obtain ⟨D,hD,hcard⟩ := hub_cd_add_one hG hW
  have := h.2 D hD
  omega

theorem components_le_one_conn {U : Finset V} (hc : (components G U).card ≤ 1) :
    U=∅ ∨ Conn G U := by
  classical
  by_cases hn : U.Nonempty
  · right
    obtain ⟨x,hx⟩ := hn
    let C := component G U x
    have hC : C∈components G U := component_mem_components hx
    have hEq : components G U = {C} := by
      apply Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hC) at hc
      simpa using hc.symm
    have hU : U=C := by
      apply Subset.antisymm ?_ component_subset
      intro y hy
      have hh := component_mem_components (G:=G) hy
      rw [hEq,mem_singleton] at hh
      change y∈C
      rw [← hh]
      exact component_self hy
    exact hU.symm ▸ component_conn hx
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hn)

theorem disconnected_components {U : Finset V} (hU : U≠∅) (h : ¬ Conn G U) :
    2 ≤ (components G U).card := by
  by_contra! hh
  rcases components_le_one_conn (by omega : (components G U).card≤1) with he|hc
  · exact hU he
  · exact h hc

noncomputable def basePlus (G : SimpleGraph V) (U : Finset V) (v w : V) : Finset V :=
  insert w (baseStar G U v)

theorem basePlus_conn {U : Finset V} (hU : Hub G U) {v w : V}
    (hv : v∉U) (hw : w∉U) (hne : w≠v) : Conn G (basePlus G U v w) :=
  conn_insert baseStar_conn (baseStar_cover hU hv hw hne)

theorem basePlus_subset {U : Finset V} {v w : V} :
    basePlus G U v w ⊆ {v,w}∪U := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · simp
  · have hh := baseStar_subset (G:=G) (U:=U) (v:=v) hx
    simpa [or_assoc,or_left_comm,or_comm] using (Or.inr hh : x=w ∨ x∈insert v U)
theorem pair_outside {U : Finset V} {v w : V} (hv : v∉U) (hw : w∉U) :
    ({v,w}:Finset V)⊆Outside U := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_outside.mpr hv
  · exact mem_outside.mpr hw
theorem pair_cover_extend {U T : Finset V} (hH : Hub G U) {v w : V}
    (hv : v∉U) (hSt : baseStar G U v⊆T) (hT : T⊆{v,w}∪U) :
    Outside U \ {v,w} ⊆ frontier G univ T := by
  apply cover_extend hSt hT
  intro z hz
  obtain ⟨hzo,hzn⟩ := mem_sdiff.mp hz
  exact baseStar_cover hH hv (mem_outside.mp hzo) (fun h=>hzn (by simp [h]))

theorem missed_not_basePlus {U C : Finset V} {v w x : V}
    (hv : v∉U) (hw : w∉U) (hC : C∈components G U)
    (hmiss : C∉contacts G U v) (hx : x∈C) :
    x∉basePlus G U v w := by
  intro hh
  rcases mem_insert.mp hh with rfl | hh
  · exact hw ((components_spec hC).1 hx)
  · exact disjoint_left.mp (missed_disjoint hv hC hmiss) hx hh

theorem hard_diff (hG : G.Connected) {U : Finset V} (h : Hard G U)
    {v w : V} (hv : v∉U) (hw : w∉U) :
    (contacts G U w \ contacts G U v).card ≤ 1 := by
  classical
  by_contra! hh
  obtain ⟨C,hC,D,hD,hCD⟩ := Finset.one_lt_card.mp hh
  obtain ⟨hc,hmC⟩ := mem_sdiff.mp hC
  obtain ⟨hd,hmD⟩ := mem_sdiff.mp hD
  have hvw : w≠v := fun e => by subst w; exact hmC hc
  obtain ⟨hc',x,hx,ex⟩ := (mem_contacts).mp hc
  obtain ⟨hd',y,hy,ey⟩ := (mem_contacts).mp hd
  have hxy : x≠y := fun e=>disjoint_left.mp (components_disjoint hc' hd' hCD) hx (e.symm ▸ hy)
  let S := basePlus G U v w
  let A : Finset V := {v,w}
  let K : Finset V := {x,y}
  have hS : Conn G S := basePlus_conn h.1 hv hw hvw
  have hcover := pair_cover_extend h.1 (v:=v) (w:=w) hv (subset_insert _ _) basePlus_subset
  have hKU : K⊆U := by
    intro z hz
    simp only [K,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (components_spec hc').1 hx
    · exact (components_spec hd').1 hy
  have hKF : K⊆frontier G univ S := by
    intro z hz
    simp only [K,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (mem_frontier G).mpr ⟨mem_univ _,missed_not_basePlus hv hw hc' hmC hx,w,by simp [S,basePlus],ex.symm⟩
    · exact (mem_frontier G).mpr ⟨mem_univ _,missed_not_basePlus hv hw hd' hmD hy,w,by simp [S,basePlus],ey.symm⟩
  have hsize : A.card ≤ K.card := by
    simp [A,K,hvw.symm,hxy]
  obtain ⟨E,hE,hEC⟩ := cd_budget hG hS (pair_outside hv hw) hcover hKU hKF hsize
  exact (not_lt_of_ge hEC) (h.2 E hE)

theorem hard_contact_le_two (hG : G.Connected) {U : Finset V} (h : Hard G U)
    {v : V} (hv : v∉U) : (contacts G U v).card ≤ 2 := by
  classical
  by_contra! hh
  obtain ⟨C,hC⟩ := card_pos.mp (by omega : 0<(contacts G U v).card)
  let K := (contacts G U v).erase C
  have hK : K⊆contacts G U v := erase_subset _ _
  have hKcard : 1<K.card := by
    dsimp [K]
    rw [card_erase_of_mem hC]
    omega
  let S := star v K
  have hS : Conn G S := star_conn hK
  have hCov : Outside U \ {v} ⊆ frontier G univ S := by
    apply cover_extend (subset_refl _)
    · simpa [singleton_union] using (star_subset (hK.trans contacts_subset))
    · intro w hw
      have hwU := mem_outside.mp (mem_sdiff.mp hw).1
      have hsome : ∃ D∈K, D∈contacts G U w := by
        by_contra! hnone
        have hs : K⊆contacts G U v \ contacts G U w := by
          intro D hD
          exact mem_sdiff.mpr ⟨hK hD,hnone D hD⟩
        have hle := card_le_card hs
        have hd := hard_diff hG h hwU hv
        omega
      obtain ⟨D,hD,hD'⟩ := hsome
      exact meets_mono ((mem_contacts).mp hD').2 (star_has hD)
  obtain ⟨hc,x,hx,ex⟩ := (mem_contacts).mp hC
  have hxS : x∉S := by
    intro hxs
    rcases mem_star.mp hxs with hEq | ⟨D,hD,hxD⟩
    · exact hv (hEq ▸ (components_spec hc).1 hx)
    · have hne : D≠C := (mem_erase.mp hD).1
      exact disjoint_left.mp (components_disjoint hc ((mem_contacts).mp (hK hD)).1 hne.symm) hx hxD
  have hxF : x∈frontier G univ S := (mem_frontier G).mpr ⟨mem_univ _,hxS,v,star_root v K,ex.symm⟩
  obtain ⟨E,hE,hEC⟩ := cd_budget hG hS (singleton_subset_iff.mpr (mem_outside.mpr hv))
    hCov (singleton_subset_iff.mpr ((components_spec hc).1 hx)) (singleton_subset_iff.mpr hxF)
    (by simp)
  exact (not_lt_of_ge hEC) (h.2 E hE)

end HubEq
