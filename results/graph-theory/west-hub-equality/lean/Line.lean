module
public import Contacts

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

def Thin (G : SimpleGraph V) (C : Finset V) (r : V) : Prop :=
  ∀ S⊆C, Conn G S → r∈S → (frontier G C S).card≤1

/-- An induced path in its linear order: rank is bijective on [0,|C|),
and neighbors in C are exactly consecutive ranks. -/
structure LineOrder (G : SimpleGraph V) (C : Finset V) where
  rank : V → ℕ
  nonempty : C.Nonempty
  bounded : ∀ x∈C, rank x < C.card
  onto : ∀ i<C.card, ∃ x∈C, rank x=i
  inj : ∀ x∈C, ∀ y∈C, rank x=rank y → x=y
  adj : ∀ x∈C, ∀ y∈C, G.Adj x y ↔ rank x+1=rank y ∨ rank y+1=rank x

def LineOrder.relabel {A B : Finset V} (L : LineOrder G A) (h : A=B) : LineOrder G B := by
  subst B
  exact L
@[simp] theorem LineOrder.relabel_rank {A B : Finset V} (L : LineOrder G A)
    (h : A=B) (x : V) : (L.relabel h).rank x=L.rank x := by
  subst B
  rfl

def Thread (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∃ L : LineOrder G C, ∀ x∈C, 0<L.rank x → L.rank x+1<C.card →
    ∀ y, G.Adj x y → y∈C

theorem thin_two_neighbors {C : Finset V} {r a b : V} (hr : r∈C)
    (ht : Thin G C r) (ha : a∈C) (hb : b∈C) (era : G.Adj r a) (erb : G.Adj r b) :
    a=b := by
  have H := ht {r} (singleton_subset_iff.mpr hr) (conn_singleton r) (mem_singleton_self r)
  have haF : a∈frontier G C {r} := (mem_frontier G).mpr ⟨ha,by
    simp only [mem_singleton]; exact fun e=>G.irrefl (e ▸ era),r,by simp,era.symm⟩
  have hbF : b∈frontier G C {r} := (mem_frontier G).mpr ⟨hb,by
    simp only [mem_singleton]; exact fun e=>G.irrefl (e ▸ erb),r,by simp,erb.symm⟩
  exact card_le_one.mp H _ haF _ hbF

theorem strip_leaf_reach {C : Finset V} {r t b : V} (ht : t∈C) (htr : t≠r)
    (huniq : ∀ z∈C, G.Adj r z → z=t) (h : Reach G C t b) (hb : b≠r) :
    Reach G (C.erase r) t b := by
  induction h with
  | refl _ => exact .refl (mem_erase.mpr ⟨htr,ht⟩)
  | @tail v w h hw e ih =>
    by_cases hvr : v=r
    · subst v
      have he := huniq w hw e
      subst w
      exact .refl (mem_erase.mpr ⟨htr,ht⟩)
    · exact .tail (ih hvr) (mem_erase.mpr ⟨hb,hw⟩) e

theorem leaf_rest_conn {C : Finset V} {r t : V} (hc : Conn G C)
    (ht : t∈C) (htr : t≠r) (huniq : ∀ z∈C, G.Adj r z → z=t) :
    Conn G (C.erase r) := by
  apply conn_of_root (mem_erase.mpr ⟨htr,ht⟩)
  intro x hx
  obtain ⟨hne,hxC⟩ := mem_erase.mp hx
  exact strip_leaf_reach ht htr huniq (hc.2 t ht x hxC) hne

theorem thin_rest {C : Finset V} {r t : V} (hr : r∈C) (ht : t∈C)
    (e : G.Adj r t) (hthin : Thin G C r) : Thin G (C.erase r) t := by
  intro S hs hc htS
  have hins : insert r S⊆C := insert_subset hr (hs.trans (erase_subset _ _))
  have hconn := conn_insert hc ⟨t,htS,e⟩
  have hsub : frontier G (C.erase r) S ⊆ frontier G C (insert r S) := by
    intro x hx
    obtain ⟨hxD,hxS,hm⟩ := (mem_frontier G).mp hx
    obtain ⟨hne,hxC⟩ := mem_erase.mp hxD
    exact (mem_frontier G).mpr ⟨hxC,by simp [hne,hxS],meets_mono hm (subset_insert _ _)⟩
  exact (card_le_card hsub).trans (hthin _ hins hconn (mem_insert_self _ _))

noncomputable def singletonLine (r : V) : LineOrder G {r} where
  rank := fun _=>0
  nonempty := ⟨r,by simp⟩
  bounded := by simp
  onto := by intro i hi; exact ⟨r,by simp,by simp at hi; omega⟩
  inj := by intro x hx y hy _; simp only [mem_singleton] at hx hy; exact hx.trans hy.symm
  adj := by intro x hx y hy; simp only [mem_singleton] at hx hy; subst x; subst y; simp

/-- Extend an ordered line by a new vertex attached only to its first vertex. -/
noncomputable def prependLine {C : Finset V} {r t : V} (hr : r∉C) (ht : t∈C)
    (L : LineOrder G C) (h0 : L.rank t=0)
    (hattach : G.Adj r t) (huniq : ∀ z∈C, G.Adj r z→z=t) :
    LineOrder G (insert r C) where
  rank := fun x=>if x=r then 0 else L.rank x+1
  nonempty := ⟨r,mem_insert_self _ _⟩
  bounded := by
    intro x hx
    rw [card_insert_of_notMem hr]
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · have hne : x≠r := fun e=>hr (e ▸ hx)
      have := L.bounded x hx
      simp [hne]; omega
  onto := by
    intro i hi
    rw [card_insert_of_notMem hr] at hi
    cases i with
    | zero => exact ⟨r,mem_insert_self _ _,by simp⟩
    | succ k =>
      obtain ⟨x,hx,hxk⟩ := L.onto k (by omega)
      have hne : x≠r := fun e=>hr (e ▸ hx)
      exact ⟨x,mem_insert_of_mem hx,by simp [hne,hxk]⟩
  inj := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with e|hx
    · subst x
      by_cases hyr : y=r
      · exact hyr.symm
      · simp [hyr] at hxy
    · have hxr : x≠r := fun e=>hr (e ▸ hx)
      rcases mem_insert.mp hy with e|hy
      · subst y
        simp [hxr] at hxy
      · have hyr : y≠r := fun e=>hr (e ▸ hy)
        exact L.inj x hx y hy (by simpa [hxr,hyr] using hxy)
  adj := by
    intro x hx y hy
    rcases mem_insert.mp hx with ex|hx <;> rcases mem_insert.mp hy with ey|hy
    · subst x; subst y; simp
    · subst x
      have hyr : y≠r := fun e=>hr (e ▸ hy)
      simp [hyr]
      constructor
      · intro h
        have := huniq y hy h
        simpa [this] using h0
      · intro h
        have he := L.inj y hy t ht (h.trans h0.symm)
        simpa [he] using hattach
    · subst y
      have hxr : x≠r := fun e=>hr (e ▸ hx)
      simp [hxr]
      constructor
      · intro h
        have := huniq x hx h.symm
        simpa [this] using h0
      · intro h
        have he := L.inj x hx t ht (h.trans h0.symm)
        simpa [he] using hattach.symm
    · have hxr : x≠r := fun e=>hr (e ▸ hx)
      have hyr : y≠r := fun e=>hr (e ▸ hy)
      simp [hxr,hyr,L.adj x hx y hy,add_assoc]

/-- A root with no connected extension having two frontier vertices is
necessarily an endpoint of an induced path spanning the whole graph. -/
theorem thin_line {C : Finset V} {r : V} (hC : Conn G C) (hr : r∈C)
    (hthin : Thin G C r) : ∃ L : LineOrder G C, L.rank r=0 := by
  classical
  suffices hh : ∀ k : ℕ, ∀ B : Finset V, B.card=k → ∀ r∈B,
      Conn G B → Thin G B r → ∃ L : LineOrder G B, L.rank r=0 from
    hh _ _ rfl r hr hC hthin
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B hcard r hr hB ht
    by_cases hsingle : B={r}
    · subst B
      exact ⟨singletonLine r,rfl⟩
    have hex : ∃ t∈B, t∉({r}:Finset V) := by
      by_contra! h
      exact hsingle (Subset.antisymm (fun t ht=>h t ht) (singleton_subset_iff.mpr hr))
    obtain ⟨a,ha,t,htB,htr,e⟩ := conn_cross hB (singleton_subset_iff.mpr hr)
      (by simp : ({r}:Finset V).Nonempty) hex
    have har : a=r := mem_singleton.mp ha
    subst a
    have htr' : t≠r := by simpa using htr
    have huniq : ∀ z∈B, G.Adj r z→z=t := fun z hz he=>thin_two_neighbors hr ht hz htB he e
    let B' := B.erase r
    have hB' : Conn G B' := leaf_rest_conn hB htB htr' huniq
    have ht' : t∈B' := mem_erase.mpr ⟨htr',htB⟩
    have hthin' := thin_rest hr htB e ht
    have hlt : B'.card<k := by
      dsimp [B']
      rw [card_erase_of_mem hr, hcard]
      have hpos := card_pos.mpr ⟨r,hr⟩
      omega
    obtain ⟨L,hL⟩ := ih _ hlt B' rfl t ht' hB' hthin'
    have hnin : r∉B' := by simp [B']
    have huniq' : ∀ z∈B', G.Adj r z→z=t :=
      fun z hz=>huniq z ((mem_erase.mp hz).2)
    have hB_eq : insert r B'=B := insert_erase hr
    let L' := prependLine hnin ht' L hL e huniq'
    have h0 : L'.rank r=0 := by simp [L',prependLine]
    exact ⟨L'.relabel hB_eq, by simpa using h0⟩

theorem thread_of_attachment_thin {C : Finset V} (hC : Conn G C)
    (hroot : ∃ r∈C, ∃ w∉C, G.Adj r w)
    (hthin : ∀ r∈C, (∃ w∉C, G.Adj r w) → Thin G C r) :
    Thread G C := by
  obtain ⟨r,hr,w,hw,e⟩ := hroot
  obtain ⟨L,_⟩ := thin_line hC hr (hthin r hr ⟨w,hw,e⟩)
  refine ⟨L,?_⟩
  intro x hx hpos hnotlast y exy
  by_contra hy
  have ht := hthin x hx ⟨y,hy,exy⟩
  obtain ⟨a,ha,haR⟩ := L.onto (L.rank x-1) (by have := L.bounded x hx; omega)
  obtain ⟨b,hb,hbR⟩ := L.onto (L.rank x+1) hnotlast
  have ea := (L.adj x hx a ha).mpr (Or.inr (by omega))
  have eb := (L.adj x hx b hb).mpr (Or.inl (by omega))
  have he := thin_two_neighbors hx ht ha hb ea eb
  rw [he] at haR
  omega

end HubEq
