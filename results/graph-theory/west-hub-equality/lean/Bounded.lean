module
public import Enumeration
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
open Finset
open scoped BigOperators
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

theorem short_interval_card {C D : Finset V} {L : LineOrder G C}
    (h : ShortInterval L D) : (C\D).card≤2 := by
  obtain ⟨lo,hi,hlo,hhi,hwidth,h⟩ := h
  have hh : (C\D).image L.rank ⊆ Ico lo hi := by
    intro i hi'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    exact mem_Ico.mpr ((h x (mem_sdiff.mp hx).1).mp (mem_sdiff.mp hx).2)
  have hc := card_le_card hh
  have hinj : Set.InjOn L.rank ↑(C\D) :=
    fun x hx y hy he=>L.inj x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 he
  rw [card_image_of_injOn hinj,Nat.card_Ico] at hc
  omega

theorem components_union {U : Finset V} :
    (components G U).biUnion id=U := by
  ext x
  simp only [mem_biUnion,id_eq]
  exact ⟨fun ⟨C,hC,hx⟩=>(components_spec hC).1 hx,
    fun hx=>⟨component G U x,component_mem_components hx,component_self hx⟩⟩

theorem deletions_union {U D : Finset V} :
    (components G U).biUnion (fun C=>C\D)=U\D := by
  ext x
  simp only [mem_biUnion,mem_sdiff]
  exact ⟨fun ⟨C,hC,hx,hn⟩=>⟨(components_spec hC).1 hx,hn⟩,
    fun ⟨hx,hn⟩=>⟨component G U x,component_mem_components hx,component_self hx,hn⟩⟩

theorem first_small_edits {U : Finset V} (hU : ThreadComponents G U)
    (ht : FirstTest G U) :
    ∃ D : Finset V, CD G D ∧ (U\D).card≤6 ∧ (D\U).card≤(U\D).card := by
  obtain ⟨D,hD,hbudget,hinterval⟩ := ht
  have hC : ∀ C∈components G U, (C\D).card≤2 := by
    intro C hc
    obtain ⟨L,_,h⟩ := hinterval C hc
    exact short_interval_card h
  have hle : (U\D).card≤∑ C∈components G U, (C\D).card := by
    rw [←deletions_union (G:=G)]
    exact card_biUnion_le
  have hsum : ∑ C∈components G U, (C\D).card≤∑ _C∈components G U, 2 := sum_le_sum hC
  simp at hsum
  exact ⟨D,hD,by have := hU.2.1; omega,hbudget⟩

/-- All subsets represented by at most k slots, each vacant or one vertex. -/
def slotSet {k : ℕ} (f : Fin k→Option V) : Finset V :=
  (univ : Finset (Fin k)).biUnion fun i => match f i with
    | none => ∅
    | some x => {x}

theorem mem_slotSet {k : ℕ} {f : Fin k→Option V} {x : V} :
    x∈slotSet f ↔ ∃ i, f i=some x := by
  simp only [slotSet,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    cases he : f i with
    | none => simp [he] at hi
    | some y => simpa [he] using (show some y=some x by simpa [he,eq_comm] using hi)
  · rintro ⟨i,hi⟩
    exact ⟨i,by simp [hi]⟩

def smallSets (k : ℕ) : Finset (Finset V) :=
  (univ : Finset (Fin k→Option V)).image slotSet

theorem smallSets_card (k : ℕ) :
    (smallSets (V:=V) k).card≤(Fintype.card V+1)^k := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_pi_const,Fintype.card_option]

theorem subset_in_smallSets {S : Finset V} {k : ℕ} (h : S.card≤k) :
    S∈smallSets k := by
  classical
  let f : Fin k→Option V := fun i=>S.toList[i.val]?
  refine mem_image.mpr ⟨f,mem_univ _,?_⟩
  ext x
  rw [mem_slotSet]
  constructor
  · rintro ⟨i,hi⟩
    have hh : x∈S.toList := List.mem_iff_getElem?.mpr ⟨i.val,hi⟩
    simpa using hh
  · intro hx
    have hh : x∈S.toList := by simpa
    obtain ⟨i,hi,hx'⟩ := List.mem_iff_getElem.mp hh
    have hik : i<k := by simpa using (lt_of_lt_of_le hi (by simpa using h : S.toList.length≤k))
    exact ⟨⟨i,hik⟩,by simp [f,List.getElem?_eq_getElem hi,hx']⟩

theorem edits_identity (U D : Finset V) : (U\(U\D))∪(D\U)=D := by
  ext x
  simp [mem_sdiff]
  tauto

/-- Actual bounded first-test search, allowing all small deletions rather
than filtering intervals (equivalent because the desired set is connected dominating). -/
def BoundedFirst (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ R∈smallSets (V:=V) 6, ∃ A∈smallSets (V:=V) 6,
    R⊆U ∧ Disjoint A U ∧ A.card≤R.card ∧ CD G ((U\R)∪A)

theorem bounded_first_iff {U : Finset V} (hU : ThreadComponents G U) :
    BoundedFirst G U ↔ FirstTest G U := by
  constructor
  · rintro ⟨R,hR,A,hA,hRU,hAU,hcard,hD⟩
    apply (first_iff_cd hU).mpr
    refine ⟨(U\R)∪A,hD,?_⟩
    have h1 := card_sdiff_add_card_eq_card hRU
    have h2 := card_union_le (U\R) A
    omega
  · intro h
    obtain ⟨D,hD,hdel,hbudget⟩ := first_small_edits hU h
    refine ⟨U\D,subset_in_smallSets hdel,D\U,subset_in_smallSets (by omega),
      sdiff_subset,?_,hbudget,?_⟩
    · exact disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp hx).2 hy
    · rw [edits_identity]
      exact hD

section Ordered
variable [LinearOrder V] [DecidableRel G.Adj]

def hubCandidates (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  (threadCandidates G ×ˢ (threadCandidates G ×ˢ threadCandidates G)).image
    (fun p=>p.1∪p.2.1∪p.2.2)

theorem hub_candidates_card : (hubCandidates G).card≤(Fintype.card V)^9 := by
  unfold hubCandidates
  apply card_image_le.trans
  rw [card_product,card_product]
  have h := thread_candidates_card (G:=G)
  calc
    _ ≤ (Fintype.card V)^3 * ((Fintype.card V)^3 * (Fintype.card V)^3) :=
      Nat.mul_le_mul h (Nat.mul_le_mul h h)
    _ = _ := by rw [← pow_add,← pow_add]

theorem hub_candidate_complete {U : Finset V} (h : ThreadComponents G U) :
    U∈hubCandidates G := by
  classical
  have hc := components_union (G:=G) (U:=U)
  by_cases htwo : (components G U).card=2
  · obtain ⟨C,D,hne,he⟩ := card_eq_two.mp htwo
    have hC : C∈components G U := by simp [he]
    have hD : D∈components G U := by simp [he]
    have htC := thread_in_candidates (h.2.2 C hC)
    have htD := thread_in_candidates (h.2.2 D hD)
    refine mem_image.mpr ⟨(C,D,D),by simp [htC,htD],?_⟩
    simpa [he,union_assoc] using hc
  · have hthree : (components G U).card=3 := by have := h.1; have := h.2.1; omega
    obtain ⟨C,D,E,_,_,_,he⟩ := card_eq_three.mp hthree
    have htC := thread_in_candidates (h.2.2 C (by simp [he]))
    have htD := thread_in_candidates (h.2.2 D (by simp [he]))
    have htE := thread_in_candidates (h.2.2 E (by simp [he]))
    refine mem_image.mpr ⟨(C,D,E),by simp [htC,htD,htE],?_⟩
    simpa [he,union_assoc] using hc

def BoundedSecond (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  ∃ W∈threadCandidates G, Hub G W ∧ Thread G W ∧ W.card=U.card
theorem bounded_second_iff {U : Finset V} : BoundedSecond G U ↔ SecondTest G U := by
  constructor
  · rintro ⟨W,_,hW,ht,hc⟩; exact ⟨W,hW,ht,hc⟩
  · rintro ⟨W,hW,ht,hc⟩; exact ⟨W,thread_in_candidates ht,hW,ht,hc⟩

/-- Exact recognition through polynomial-size finite candidate families.
The underlying graph's ordering and decidable edge test are ordinary input
representations of a finite graph; no structural hypothesis is added. -/
theorem bounded_recognition (hG : G.Connected) :
    hNumber G<hcNumber G hG ↔
    ∃ U∈hubCandidates G, Hub G U ∧ ThreadComponents G U ∧
      ¬BoundedFirst G U ∧ ¬BoundedSecond G U := by
  rw [characterize_strict_gap hG]
  constructor
  · rintro ⟨U,hU,hT,hf,hs⟩
    exact ⟨U,hub_candidate_complete hT,hU,hT,
      fun h=>hf ((bounded_first_iff hT).mp h),fun h=>hs (bounded_second_iff.mp h)⟩
  · rintro ⟨U,_,hU,hT,hf,hs⟩
    exact ⟨U,hU,hT,fun h=>hf ((bounded_first_iff hT).mpr h),fun h=>hs (bounded_second_iff.mpr h)⟩
end Ordered
end HubEq
