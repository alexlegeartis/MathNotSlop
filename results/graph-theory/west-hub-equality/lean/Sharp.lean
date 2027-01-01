module
public import Example

@[expose] public section
open Finset
namespace HubEq.ThreeWeb
variable {m : Fin 3 → ℕ}

noncomputable def selected (U : Finset (Vert m)) : Finset (Fin 3) := by
  classical
  exact univ.filter fun i=>center m i∈U
@[simp] theorem mem_selected {U : Finset (Vert m)} {i : Fin 3} :
    i∈selected U ↔ center m i∈U := by
  classical
  simp [selected]

theorem two_centers_outside_leaf (hm : ∀ i,2≤m i) {U : Finset (Vert m)}
    (hU : U.card≤3) {j k : Fin 3} (hjk : j≠k)
    (hj : center m j∈U) (hk : center m k∈U) (i : Fin 3) :
    ∃ a : Fin (m i), leaf m i a∉U := by
  classical
  by_contra! hnone
  have hp : pairLeaf hm i⊆U := by
    intro x hx
    obtain ⟨a,ha⟩ := pairLeaf_mem hx
    exact ha.symm ▸ hnone a
  have hc : ({center m j,center m k}:Finset (Vert m))⊆U :=
    insert_subset hj (singleton_subset_iff.mpr hk)
  have he : Disjoint ({center m j,center m k}:Finset (Vert m)) (pairLeaf hm i) := by
    refine disjoint_left.mpr fun x hx hy=>?_
    obtain ⟨a,ha⟩ := pairLeaf_mem hy
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with hx|hx
    · exact center_ne_leaf m j i a (hx.symm.trans ha)
    · exact center_ne_leaf m k i a (hx.symm.trans ha)
  have hle := card_le_card (union_subset hc hp)
  rw [card_union_of_disjoint he,card_pair (fun e=>(hjk ((center_inj m).mp e))),pairLeaf_card] at hle
  omega

theorem reach_independent {U : Finset (Vert m)} {a b : Vert m}
    (hi : ∀ x∈U,∀ y∈U, ¬ (graph m).Adj x y)
    (h : Reach (graph m) U a b) : b=a :=
  reach_isolated (fun x hx=>hi a h.start x hx) h

/-- At most one selected center cannot be a hub of order <=3. -/
theorem not_one_center (hm : ∀ i,2≤m i) {U : Finset (Vert m)}
    (hcard : U.card≤3) (hH : Hub (graph m) U) {j : Fin 3}
    (hsel : selected U={j}) : False := by
  classical
  have hj : center m j∈U := mem_selected.mp (hsel.symm ▸ mem_singleton_self j)
  have hpair : pairLeaf hm j⊆U := by
    intro x hx
    obtain ⟨a,ha⟩ := pairLeaf_mem hx
    by_contra hh
    obtain ⟨k,hkj,hk⟩ := exterior_leaf_has_center hm hcard hH
      (show leaf m j a∉U from ha ▸ hh)
    have hks : k∈selected U := mem_selected.mpr hk
    rw [hsel,mem_singleton] at hks
    exact hkj hks
  have hset : U=insert (center m j) (pairLeaf hm j) := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hj hpair)
    rw [card_insert_of_notMem, pairLeaf_card]
    · omega
    · intro he
      obtain ⟨a,ha⟩ := pairLeaf_mem he
      exact center_ne_leaf m j j a ha
  have hind : ∀ x∈U,∀ y∈U, ¬(graph m).Adj x y := by
    intro x hx y hy
    rw [hset] at hx hy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact center_center m _ _
    · obtain ⟨a,rfl⟩ := pairLeaf_mem hy
      simp
    · obtain ⟨a,rfl⟩ := pairLeaf_mem hx
      simp
    · obtain ⟨a,rfl⟩ := pairLeaf_mem hx
      obtain ⟨b,rfl⟩ := pairLeaf_mem hy
      exact leaf_leaf m _ _ _ _
  obtain ⟨i,hij,_⟩ := other j j
  have hi : center m i∉U := by
    intro he
    have his : i∈selected U := mem_selected.mpr he
    rw [hsel,mem_singleton] at his
    exact hij his
  let l := leaf m i ⟨0,by have := hm i; omega⟩
  have hl : l∉U := by
    intro he
    rw [hset] at he
    rcases mem_insert.mp he with he|he
    · exact leaf_ne_center m j i _ he
    · obtain ⟨a,ha⟩ := pairLeaf_mem he
      exact hij (leaf_type_eq m ha)
  rcases hH (center m i) hi l hl with he|he|⟨a,ha,b,hb,ea,hreach,eb⟩
  · exact center_ne_leaf m i i _ he
  · exact he rfl
  · have he := reach_independent hind hreach
    subst b
    cases a with
    | inl k => exact ea
    | inr c => exact eb

theorem not_two_centers (hm : ∀ i,2≤m i) {U : Finset (Vert m)}
    (hcard : U.card≤3) (hH : Hub (graph m) U) {j k : Fin 3}
    (hjk : j≠k) (hsel : selected U={j,k}) : False := by
  classical
  have hj : center m j∈U := mem_selected.mp (by simp [hsel])
  have hk : center m k∈U := mem_selected.mp (by simp [hsel])
  obtain ⟨i,hij,hik⟩ := other j k
  have hi : center m i∉U := by
    intro he
    have his : i∈selected U := mem_selected.mpr he
    simp [hsel,hij,hik] at his
  obtain ⟨c,hc⟩ := two_centers_outside_leaf hm hcard hjk hj hk i
  have hsome : ∃ t : Fin 3, ∃ d : Fin (m t), t≠i ∧ leaf m t d∈U := by
    rcases hH (center m i) hi (leaf m i c) hc with he|he|⟨a,ha,b,hb,ea,_,_⟩
    · exact False.elim (center_ne_leaf m i i c he)
    · exact False.elim (he rfl)
    · cases a with
      | inl s => exact False.elim ea
      | inr d => exact ⟨d.1,d.2,(show i≠d.1 from ea).symm,ha⟩
  obtain ⟨t,d,hti,htU⟩ := hsome
  let l := leaf m t d
  have hset : U={center m j,center m k,l} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hj (insert_subset hk (singleton_subset_iff.mpr htU))
    · have hnot : center m j∉({center m k,l}:Finset (Vert m)) :=
        fun e=>by simp [l,hjk] at e
      rw [card_insert_of_notMem hnot,card_pair (center_ne_leaf m k t d)]
      omega
  obtain ⟨a,ha⟩ := two_centers_outside_leaf hm hcard hjk hj hk j
  obtain ⟨b,hb⟩ := two_centers_outside_leaf hm hcard hjk hj hk k
  have hreach : Reach (graph m) U (center m k) (center m j) := by
    rcases hH (leaf m j a) ha (leaf m k b) hb with he|he|⟨x,hx,y,hy,ex,hr,ey⟩
    · exact False.elim (hjk (leaf_type_eq m he))
    · exact False.elim he
    have hxe : x=center m k := by
      rw [hset] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact False.elim (ex rfl)
      · rfl
      · exact False.elim ex
    have hye : y=center m j := by
      rw [hset] at hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · rfl
      · exact False.elim (ey rfl)
      · exact False.elim ey
    rw [hxe,hye] at hr
    exact hr
  rcases all_three hij hik hjk (t:=t) with hei|hej|hek
  · exact hti hei
  · subst t
    have hiJ : ∀ z∈U, ¬(graph m).Adj (center m j) z := by
      intro z hz
      rw [hset] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · simp
      · simp
      · simp [l]
    exact hjk ((center_inj m).mp (reach_isolated hiJ hreach.symm).symm)
  · subst t
    have hiK : ∀ z∈U, ¬(graph m).Adj (center m k) z := by
      intro z hz
      rw [hset] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · simp
      · simp
      · simp [l]
    exact hjk ((center_inj m).mp (reach_isolated hiK hreach))

theorem unique_small_hub (hm : ∀ i,2≤m i) {U : Finset (Vert m)}
    (hcard : U.card≤3) (hH : Hub (graph m) U) : U=centers m := by
  classical
  have hc : (selected U).card≤3 := by
    simpa using card_le_card (subset_univ (selected U))
  by_cases h0 : (selected U).card=0
  · have hse := card_eq_zero.mp h0
    obtain ⟨i,_,a,ha⟩ := other_exterior_leaf hm hcard (0:Fin 3)
    obtain ⟨j,_,hj⟩ := exterior_leaf_has_center hm hcard hH ha
    have hs := mem_selected.mpr hj
    simpa [hse] using hs
  by_cases h1 : (selected U).card=1
  · obtain ⟨j,hj⟩ := card_eq_one.mp h1
    exact False.elim (not_one_center hm hcard hH hj)
  by_cases h2 : (selected U).card=2
  · obtain ⟨j,k,hjk,hjk'⟩ := card_eq_two.mp h2
    exact False.elim (not_two_centers hm hcard hH hjk hjk')
  have hc3 : (selected U).card=3 := by omega
  have hall : selected U=univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hc3])
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,rfl⟩ := (mem_centers m).mp hx
    exact mem_selected.mp (by simp [hall])
  · rw [centers_card]
    exact hcard

theorem centers_independent : ∀ x∈centers m,∀ y∈centers m, ¬(graph m).Adj x y := by
  intro x hx y hy
  obtain ⟨i,rfl⟩ := (mem_centers m).mp hx
  obtain ⟨j,rfl⟩ := (mem_centers m).mp hy
  exact center_center m i j

theorem centers_not_conn : ¬ Conn (graph m) (centers m) := by
  intro hc
  have hx : center m 0∈centers m := (mem_centers m).mpr ⟨0,rfl⟩
  have hy : center m 1∈centers m := (mem_centers m).mpr ⟨1,rfl⟩
  have he := reach_independent centers_independent (hc.2 _ hx _ hy)
  have hh := (center_inj m).mp he
  exact (by decide : (1:Fin 3)≠0) hh

theorem centers_not_chub : ¬ CHub (graph m) (centers m) := by
  intro h
  rcases h.2 with he | hc
  · have hh := centers_card m
    rw [he,card_empty] at hh
    omega
  · exact centers_not_conn hc

theorem centers_components : (components (graph m) (centers m)).card=3 := by
  classical
  have hc : ∀ x∈centers m, component (graph m) (centers m) x = {x} := by
    intro x hx
    ext y
    simp only [mem_component,mem_singleton]
    exact ⟨reach_independent centers_independent,fun h=>h.symm ▸ Reach.refl hx⟩
  have hinj : Set.InjOn (component (graph m) (centers m)) ↑(centers m) := by
    intro x hx y hy he
    rw [hc _ hx,hc _ hy] at he
    exact singleton_inj.mp he
  rw [components,card_image_of_injOn hinj,centers_card]

/-- Sharpness for arbitrary three independent leaf classes, each of size ≥2. -/
theorem sharp_family (hm : ∀ i,2≤m i) :
    hNumber (graph m)=3 ∧ hcNumber (graph m) (graph_connected hm)=4 ∧
    (components (graph m) (centers m)).card=3 ∧
    ∀ U, Hub (graph m) U → U.card≤3 → U=centers m := by
  have hh := hNumber_le (G:=graph m) centers_hub
  rw [centers_card] at hh
  obtain ⟨U,hU,hu⟩ := hNumber_spec (G:=graph m)
  have he := unique_small_hub hm (by omega) hU
  rw [he,centers_card] at hu
  have hbound := hc_le_gamma (graph_connected hm)
  have hbound' := gamma_le_h_succ (graph_connected hm)
  have hhc : 3<hcNumber (graph m) (graph_connected hm) := by
    by_contra! h
    obtain ⟨W,hW,hw⟩ := hcNumber_spec (graph_connected hm)
    have he := unique_small_hub hm (by omega) hW.1
    exact centers_not_chub (he ▸ hW)
  exact ⟨hu.symm,by omega,centers_components,fun U hU hcard=>unique_small_hub hm hcard hU⟩

#print axioms HubEq.ThreeWeb.sharp_family
end HubEq.ThreeWeb
