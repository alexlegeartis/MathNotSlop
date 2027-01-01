module
public import Hard

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

theorem hard_no_universal (hG : G.Connected) {U : Finset V} (h : Hard G U)
    (hr : 2≤(components G U).card) {C : Finset V} (hC : C∈components G U) :
    ∃ v∉U, C∉contacts G U v := by
  classical
  by_contra! huni
  have hex : ∃ D∈components G U, D≠C := by
    by_contra! hn
    have hsub : components G U⊆{C} := fun a ha=>mem_singleton.mpr (hn a ha)
    have hle := card_le_card hsub
    simp only [card_singleton] at hle
    omega
  obtain ⟨D,hD,hne⟩ := hex
  obtain ⟨v,hv,hD'⟩ := contacts_cover_all hG (hard_proper hG h) hD
  obtain ⟨_,x,hx,ex⟩ := (mem_contacts).mp hD'
  let S := star v {C}
  have hK : ({C}:Finset (Finset V))⊆contacts G U v := singleton_subset_iff.mpr (huni v hv)
  have hS : Conn G S := star_conn hK
  have hcov : Outside U \ {v} ⊆ frontier G univ S := by
    apply cover_extend (subset_refl _)
    · simpa [singleton_union] using (star_subset (hK.trans contacts_subset))
    · intro w hw
      have hwU := mem_outside.mp (mem_sdiff.mp hw).1
      exact meets_mono ((mem_contacts).mp (huni w hwU)).2 (star_has (mem_singleton_self C))
  have hxS : x∉S := by
    intro hs
    rcases mem_star.mp hs with he | ⟨E,hE,hxE⟩
    · exact hv (he ▸ (components_spec hD).1 hx)
    · have hEq : E=C := mem_singleton.mp hE
      subst E
      exact disjoint_left.mp (components_disjoint hD hC hne) hx hxE
  have hxF := (mem_frontier G).mpr ⟨mem_univ _,hxS,v,star_root v _,ex.symm⟩
  obtain ⟨E,hE,hEC⟩ := cd_budget hG hS (singleton_subset_iff.mpr (mem_outside.mpr hv))
    hcov (singleton_subset_iff.mpr ((components_spec hD).1 hx)) (singleton_subset_iff.mpr hxF)
    (by simp)
  exact (not_lt_of_ge hEC) (h.2 E hE)

theorem eq_singleton_of_small {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x∈S) (hs : S.card ≤ 1) : S={x} := by
  have he : ∀ a∈S, a=x := fun a ha=>Finset.card_le_one.mp hs a ha x hx
  ext a
  exact ⟨fun ha=>mem_singleton.mpr (he a ha),fun ha=>(mem_singleton.mp ha).symm ▸ hx⟩

theorem hard_two_contact (hG : G.Connected) {U : Finset V} (h : Hard G U)
    (hr : 2≤(components G U).card) :
    ∃ v∉U, 2≤(contacts G U v).card := by
  classical
  by_contra! hone
  obtain ⟨C,hC,D,hD,hCD⟩ := one_lt_card.mp (by omega : 1<(components G U).card)
  obtain ⟨v,hv,hvC⟩ := contacts_cover_all hG (hard_proper hG h) hC
  obtain ⟨w,hw,hwD⟩ := contacts_cover_all hG (hard_proper hG h) hD
  have hvEq := eq_singleton_of_small hvC (by have := hone v hv; omega)
  have hwEq := eq_singleton_of_small hwD (by have := hone w hw; omega)
  have hvw : v≠w := fun he => by
    subst w
    rw [hvEq] at hwD
    exact hCD (mem_singleton.mp hwD).symm
  have evw : G.Adj v w := by
    rcases hub_pair h.1 hv hw with he | he | ⟨E,hE,hE'⟩
    · exact False.elim (hvw he)
    · exact he
    · rw [hvEq,mem_singleton] at hE
      rw [hwEq,mem_singleton] at hE'
      exact False.elim (hCD (hE.symm.trans hE'))
  obtain ⟨_,x,hx,ex⟩ := (mem_contacts).mp hvC
  obtain ⟨_,y,hy,ey⟩ := (mem_contacts).mp hwD
  have hxy : x≠y := fun e => disjoint_left.mp (components_disjoint hC hD hCD) hx (e.symm ▸ hy)
  let A : Finset V := {v,w}
  let K : Finset V := {x,y}
  have hS : Conn G A := by
    change Conn G (insert v {w})
    exact conn_insert (conn_singleton w) ⟨w,by simp,evw⟩
  have hcover : Outside U \ A ⊆ frontier G univ A := by
    intro z hz
    obtain ⟨hzU,hzA⟩ := mem_sdiff.mp hz
    have hzv : z≠v := fun e=>hzA (by simp [A,e])
    have hzw : z≠w := fun e=>hzA (by simp [A,e])
    have hM : Meets G z A := by
      by_cases ezv : G.Adj z v
      · exact ⟨v,by simp [A],ezv⟩
      by_cases ezw : G.Adj z w
      · exact ⟨w,by simp [A],ezw⟩
      have hcz : C∈contacts G U z := by
        rcases hub_pair h.1 (mem_outside.mp hzU) hv with e | e | ⟨B,hB,hB'⟩
        · exact False.elim (hzv e)
        · exact False.elim (ezv e)
        · rw [hvEq,mem_singleton] at hB'
          exact hB' ▸ hB
      have hdz : D∈contacts G U z := by
        rcases hub_pair h.1 (mem_outside.mp hzU) hw with e | e | ⟨B,hB,hB'⟩
        · exact False.elim (hzw e)
        · exact False.elim (ezw e)
        · rw [hwEq,mem_singleton] at hB'
          exact hB' ▸ hB
      exact False.elim (hCD (card_le_one.mp (by have := hone z (mem_outside.mp hzU); omega) _ hcz _ hdz))
    exact (mem_frontier G).mpr ⟨mem_univ _,hzA,hM⟩
  have hxU := (components_spec hC).1 hx
  have hyU := (components_spec hD).1 hy
  have hKU : K⊆U := by
    intro z hz
    simp only [K,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have hKF : K⊆frontier G univ A := by
    intro z hz
    apply (mem_frontier G).mpr
    simp only [K,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨mem_univ _,fun ha=>(mem_outside.mp (pair_outside hv hw ha)) hxU,v,by simp [A],ex.symm⟩
    · exact ⟨mem_univ _,fun ha=>(mem_outside.mp (pair_outside hv hw ha)) hyU,w,by simp [A],ey.symm⟩
  have hsize : A.card ≤ K.card := by simp [A,K,hvw,hxy]
  obtain ⟨E,hE,hEC⟩ := cd_budget hG hS (pair_outside hv hw) hcover hKU hKF hsize
  exact (not_lt_of_ge hEC) (h.2 E hE)

section Family
variable {α I : Type*} [DecidableEq α]

theorem pair_hits_of_diff {A B : Finset α} {a b : α} (ha : a∈A) (hb : b∈A)
    (hne : a≠b) (h : (A\B).card≤1) : a∈B ∨ b∈B := by
  by_contra! hh
  exact hne (card_le_one.mp h _ (mem_sdiff.mpr ⟨ha,hh.1⟩) _ (mem_sdiff.mpr ⟨hb,hh.2⟩))

theorem eq_pair_of_two {S : Finset α} {a b : α} (ha : a∈S) (hb : b∈S)
    (hne : a≠b) (h : S.card≤2) : S={a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset ha (singleton_subset_iff.mpr hb)
  · simpa [card_pair hne] using h

/-- If two singleton members are a and b, every member meeting {a,b}
is contained in that pair under the one-sided-difference condition. -/
theorem singleton_pair_bound (F : I→Finset α) (W : Finset α)
    (hcover : ∀ x∈W, ∃ j, x∈F j) (hdiff : ∀ i j, (F i\F j).card≤1)
    {i j k : I} {a b : α} (hne : a≠b) (ha : F i={a,b})
    (hb : F j={a}) (hc : F k={b}) : W.card≤2 := by
  classical
  have hs : W⊆{a,b} := by
    intro x hx
    by_contra hh
    obtain ⟨t,ht⟩ := hcover x hx
    have hxa : x≠a := fun e=>hh (by simp [e])
    have hxb : x≠b := fun e=>hh (by simp [e])
    have hhit := pair_hits_of_diff (A:=F i) (B:=F t) (a:=a) (b:=b)
      (by simp [ha]) (by simp [ha]) hne (hdiff i t)
    rcases hhit with h1 | h2
    · have H := hdiff t k
      rw [hc] at H
      exact hxa (card_le_one.mp H _ (by simp [ht,hxb]) _ (by simp [h1,hne]))
    · have H := hdiff t j
      rw [hb] at H
      exact hxb (card_le_one.mp H _ (by simp [ht,hxa]) _ (by simp [h2,hne.symm]))
  exact (card_le_card hs).trans card_le_two

theorem family_three_bound (F : I→Finset α) (W : Finset α)
    (hsub : ∀ i, F i⊆W) (hcover : ∀ x∈W, ∃ j, x∈F j)
    (hnouniv : ∀ x∈W, ∃ j, x∉F j)
    (hsmall : ∀ i, (F i).card≤2) (hdiff : ∀ i j, (F i\F j).card≤1)
    (hbig : ∃ i, 2≤(F i).card) :
    W.card≤3 := by
  classical
  obtain ⟨i,hi⟩ := hbig
  obtain ⟨a,b,hab,hA⟩ := card_eq_two.mp (by have := hsmall i; omega : (F i).card=2)
  have ha : a∈F i := by simp [hA]
  have hb : b∈F i := by simp [hA]
  obtain ⟨j,haj⟩ := hnouniv a (hsub i ha)
  obtain ⟨k,hbk⟩ := hnouniv b (hsub i hb)
  have hbj : b∈F j := (pair_hits_of_diff ha hb hab (hdiff i j)).resolve_left haj
  have hak : a∈F k := (pair_hits_of_diff ha hb hab (hdiff i k)).resolve_right hbk
  by_cases hj : (F j).card≤1
  · have hB := eq_singleton_of_small hbj hj
    have hCsmall := hdiff k j
    rw [hB, sdiff_singleton_eq_erase, erase_eq_of_notMem hbk] at hCsmall
    have hC := eq_singleton_of_small hak hCsmall
    exact (singleton_pair_bound F W hcover hdiff hab hA hC hB).trans (by omega)
  by_cases hk : (F k).card≤1
  · have hC := eq_singleton_of_small hak hk
    have hBsmall := hdiff j k
    rw [hC, sdiff_singleton_eq_erase, erase_eq_of_notMem haj] at hBsmall
    have hB := eq_singleton_of_small hbj hBsmall
    exact (singleton_pair_bound F W hcover hdiff hab hA hC hB).trans (by omega)
  obtain ⟨c,hcj,hcb⟩ : ∃ c∈F j,c≠b := by
    by_contra! H
    have hs : F j⊆{b} := fun c hc=>mem_singleton.mpr (H c hc)
    have := card_le_card hs
    simp only [card_singleton] at this
    omega
  have hca : c≠a := fun e=>haj (e ▸ hcj)
  have hck : c∈F k := (pair_hits_of_diff hbj hcj hcb.symm (hdiff j k)).resolve_left hbk
  have hB := eq_pair_of_two hbj hcj hcb.symm (hsmall j)
  have hC := eq_pair_of_two hak hck hca.symm (hsmall k)
  have hsub3 : W⊆{a,b,c} := by
    intro x hx
    by_contra hn
    have hxa : x≠a := fun e=>hn (by simp [e])
    have hxb : x≠b := fun e=>hn (by simp [e])
    have hxc : x≠c := fun e=>hn (by simp [e])
    obtain ⟨t,ht⟩ := hcover x hx
    rcases pair_hits_of_diff ha hb hab (hdiff i t) with h1|h2
    · have hpair := eq_pair_of_two ht h1 hxa (hsmall t)
      have hh := pair_hits_of_diff hbj hcj hcb.symm (hdiff j t)
      rw [hpair] at hh
      simp [hxb.symm,hab.symm,hxc.symm,hca] at hh
    · have hpair := eq_pair_of_two ht h2 hxb (hsmall t)
      have hh := pair_hits_of_diff hak hck hca.symm (hdiff k t)
      rw [hpair] at hh
      simp [hxa.symm,hab,hxc.symm,hcb] at hh
  exact (card_le_card hsub3).trans (by
    calc
      ({a,b,c}:Finset α).card ≤ ({b,c}:Finset α).card+1 := card_insert_le _ _
      _ ≤ 3 := by have := (card_le_two (a:=b) (b:=c)); omega)
end Family

theorem hard_at_most_three (hG : G.Connected) {U : Finset V} (h : Hard G U)
    (hr : 2≤(components G U).card) :
    (components G U).card≤3 := by
  classical
  let F : {x : V // x∉U} → Finset (Finset V) := fun v=>contacts G U v
  apply family_three_bound F (components G U)
  · intro i
    exact contacts_subset
  · intro C hC
    obtain ⟨v,hv,hh⟩ := contacts_cover_all hG (hard_proper hG h) hC
    exact ⟨⟨v,hv⟩,hh⟩
  · intro C hC
    obtain ⟨v,hv,hh⟩ := hard_no_universal hG h hr hC
    exact ⟨⟨v,hv⟩,hh⟩
  · intro i
    exact hard_contact_le_two hG h i.property
  · intro i j
    exact hard_diff hG h j.property i.property
  · obtain ⟨v,hv,hc⟩ := hard_two_contact hG h hr
    exact ⟨⟨v,hv⟩,hc⟩

end HubEq
