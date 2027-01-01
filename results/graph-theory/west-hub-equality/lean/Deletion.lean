module
public import Threads
public import Mathlib.Data.Finset.Max

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

theorem LineOrder.conn {C : Finset V} (L : LineOrder G C) : Conn G C := by
  obtain ⟨r,hr,h0⟩ := L.onto 0 (card_pos.mpr L.nonempty)
  apply conn_of_root hr
  have hh : ∀ n : ℕ, ∀ x∈C, L.rank x=n → Reach G C r x := by
    intro n
    induction n with
    | zero =>
      intro x hx he
      have := L.inj x hx r hr (he.trans h0.symm)
      subst x
      exact .refl hr
    | succ n ih =>
      intro x hx he
      have hlt : n<C.card := by have := L.bounded x hx; omega
      obtain ⟨a,ha,haR⟩ := L.onto n hlt
      exact .tail (ih a ha haR) hx ((L.adj a ha x hx).mpr (Or.inl (by omega)))
  exact fun x hx => hh _ x hx rfl

theorem thread_conn {C : Finset V} (h : Thread G C) : Conn G C :=
  let ⟨L,_⟩ := h; L.conn

theorem cd_has_exterior {U D : Finset V} (hr : 2≤(components G U).card)
    (hD : CD G D) : ∃ z∈D, z∉U := by
  classical
  by_contra! hDU
  obtain ⟨x,hxD⟩ := hD.1.1
  let C := component G U x
  have hC : C∈components G U := component_mem_components (hDU x hxD)
  have hDC : D⊆C := fun z hz => (mem_component G).mpr ((hD.1.2 x hxD z hz).mono hDU)
  have hex : ∃ E∈components G U, E≠C := by
    by_contra! hn
    have hsub : components G U⊆{C} := fun a ha=>mem_singleton.mpr (hn a ha)
    have hle := card_le_card hsub
    simp only [card_singleton] at hle
    omega
  obtain ⟨E,hE,hEC⟩ := hex
  obtain ⟨y,hy⟩ := (components_spec hE).2.1.1
  have hyC : y∉C := fun h=>disjoint_left.mp (components_disjoint hE hC hEC) hy h
  have hyD : y∉D := fun h=>hyC (hDC h)
  obtain ⟨z,hz,hzy⟩ := hD.2 y hyD
  exact hyC (comp_closed hC (hDC hz) ((components_spec hE).1 hy) hzy.symm)

/-- Omitted vertices cannot enclose a retained vertex: such a vertex lies
in a trapped segment of the connected dominating set. -/
theorem no_enclosed_retained {C D : Finset V} (L : LineOrder G C)
    (hinside : ∀ x∈C, 0<L.rank x → L.rank x+1<C.card → ∀ y, G.Adj x y → y∈C)
    (hD : CD G D) (hout : ∃ z∈D, z∉C) {a b x : V}
    (haC : a∈C) (hbC : b∈C) (hxC : x∈C) (haD : a∉D) (hbD : b∉D)
    (hxD : x∈D) (hax : L.rank a<L.rank x) (hxb : L.rank x<L.rank b) : False := by
  obtain ⟨z,hzD,hzC⟩ := hout
  have hinv : ∀ t, Reach G D x t → t∈C ∧ L.rank a<L.rank t ∧ L.rank t<L.rank b := by
    intro t ht
    induction ht with
    | refl _ => exact ⟨hxC,hax,hxb⟩
    | @tail v w h hw e ih =>
      have hwC := hinside v ih.1 (by omega) (by have := L.bounded b hbC; omega) w e
      have hh := (L.adj v ih.1 w hwC).mp e
      have hlo : L.rank a<L.rank w := by
        by_contra! hn
        have he : L.rank w=L.rank a := by omega
        exact haD ((L.inj w hwC a haC he) ▸ hw)
      have hhi : L.rank w<L.rank b := by
        by_contra! hn
        have he : L.rank w=L.rank b := by omega
        exact hbD ((L.inj w hwC b hbC he) ▸ hw)
      exact ⟨hwC,hlo,hhi⟩
  exact hzC (hinv z (hD.1.2 x hxD z hzD)).1

def ShortInterval {C : Finset V} (L : LineOrder G C) (D : Finset V) : Prop :=
  ∃ lo hi : ℕ, lo≤hi ∧ hi≤C.card ∧ hi-lo≤2 ∧
    ∀ x∈C, x∉D ↔ lo≤L.rank x ∧ L.rank x<hi

theorem thread_short_interval {C D : Finset V} (L : LineOrder G C)
    (hinside : ∀ x∈C, 0<L.rank x → L.rank x+1<C.card → ∀ y, G.Adj x y → y∈C)
    (hD : CD G D) (hout : ∃ z∈D, z∉C) :
    ShortInterval L D := by
  classical
  let R := (C\D).image L.rank
  by_cases hn : R.Nonempty
  · let lo := R.min' hn
    let high := R.max' hn
    have hlo := R.min'_mem hn
    have hhi := R.max'_mem hn
    obtain ⟨a,ha,haR⟩ := mem_image.mp hlo
    obtain ⟨b,hb,hbR⟩ := mem_image.mp hhi
    obtain ⟨haC,haD⟩ := mem_sdiff.mp ha
    obtain ⟨hbC,hbD⟩ := mem_sdiff.mp hb
    have hlohi : lo≤high := Finset.min'_le_max' R hn
    have hhigh : high<C.card := by have := L.bounded b hbC; omega
    have hinterval : ∀ x∈C, x∉D ↔ lo≤L.rank x ∧ L.rank x<high+1 := by
      intro x hxC
      constructor
      · intro hxD
        have hxR : L.rank x∈R := mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hxC,hxD⟩,rfl⟩
        exact ⟨R.min'_le _ hxR,by have := R.le_max' _ hxR; omega⟩
      · intro hx
        by_cases he : L.rank x=lo
        · exact fun hz=>haD ((L.inj x hxC a haC (he.trans haR.symm)) ▸ hz)
        by_cases he' : L.rank x=high
        · exact fun hz=>hbD ((L.inj x hxC b hbC (he'.trans hbR.symm)) ▸ hz)
        intro hxD
        exact no_enclosed_retained L hinside hD hout haC hbC hxC haD hbD hxD (by omega) (by omega)
    have hwidth : high+1-lo≤2 := by
      by_contra! hh
      obtain ⟨x,hxC,hxR⟩ := L.onto (lo+1) (by omega)
      have hxD := (hinterval x hxC).mpr ⟨by omega,by omega⟩
      obtain ⟨y,hyD,exy⟩ := hD.2 x hxD
      have hyC := hinside x hxC (by omega) (by omega) y exy
      have hadj := (L.adj x hxC y hyC).mp exy
      exact ((hinterval y hyC).mpr ⟨by omega,by omega⟩) hyD
    exact ⟨lo,high+1,by omega,by omega,hwidth,hinterval⟩
  · refine ⟨0,0,by omega,by omega,by omega,?_⟩
    intro x hx
    simp only [Nat.zero_le,true_and,Nat.not_lt_zero, iff_false,not_not]
    by_contra hxd
    exact hn ⟨L.rank x, mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxd⟩,rfl⟩⟩

/-- The additions and deletions budget is exactly a total size budget. -/
theorem budget_equiv (U D : Finset V) :
    (D\U).card≤(U\D).card ↔ D.card≤U.card := by
  have h1 := card_sdiff_add_card_inter D U
  have h2 := card_sdiff_add_card_inter U D
  rw [inter_comm D U] at h1
  omega

def ThreadComponents (G : SimpleGraph V) (U : Finset V) : Prop :=
  2≤(components G U).card ∧ (components G U).card≤3 ∧
    ∀ C∈components G U, Thread G C

def FirstTest (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ D : Finset V, CD G D ∧ (D\U).card≤(U\D).card ∧
    ∀ C∈components G U, ∃ L : LineOrder G C,
      (∀ x∈C, 0<L.rank x → L.rank x+1<C.card → ∀ y, G.Adj x y → y∈C) ∧ ShortInterval L D

def SecondTest (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ W : Finset V, Hub G W ∧ Thread G W ∧ W.card=U.card

theorem first_iff_cd {U : Finset V} (hU : ThreadComponents G U) :
    FirstTest G U ↔ ∃ D : Finset V, CD G D ∧ D.card≤U.card := by
  constructor
  · rintro ⟨D,hD,hbudget,_⟩
    exact ⟨D,hD,(budget_equiv U D).mp hbudget⟩
  · rintro ⟨D,hD,hcard⟩
    obtain ⟨z,hzD,hzU⟩ := cd_has_exterior hU.1 hD
    refine ⟨D,hD,(budget_equiv U D).mpr hcard,?_⟩
    intro C hC
    obtain ⟨L,hi⟩ := hU.2.2 C hC
    exact ⟨L,hi,thread_short_interval L hi hD ⟨z,hzD,fun hz=>hzU ((components_spec hC).1 hz)⟩⟩

end HubEq
