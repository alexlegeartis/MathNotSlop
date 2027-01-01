module
public import Bounded
public import Mathlib.Data.List.Nodup

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)
variable [LinearOrder V] [DecidableRel G.Adj]

def traceTail (a b : V) : ℕ→List V
  | 0 => []
  | n+1 => match nextVertex G a b with
    | none => []
    | some c => c :: traceTail b c n

theorem traceTail_set (a b : V) (n : ℕ) :
    (traceTail G a b n).toFinset=extendSet G a b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [traceTail,extendSet]
    cases he : nextVertex G a b
    · rfl
    · simp [ih]

def codeTrace (a b : V) (n : ℕ) : List V :=
  match n with
  | 0 => [a]
  | k+1 => a::b::traceTail G a b k

theorem codeTrace_set (a b : V) (n : ℕ) :
    (codeTrace G a b n).toFinset=codeSet G a b n := by
  cases n with
  | zero => rfl
  | succ n => simp [codeTrace,codeSet,traceTail_set]

variable {G}
theorem tail_ordered {C : Finset V} (L : LineOrder G C)
    (hi : ∀ x∈C, 0<L.rank x → L.rank x+1<C.card → ∀ y, G.Adj x y → y∈C) :
    ∀ n : ℕ, ∀ a∈C, ∀ b∈C, L.rank a+1=L.rank b → L.rank b+n<C.card →
      (traceTail G a b n).length=n ∧
      ∀ i : Fin (traceTail G a b n).length,
        (traceTail G a b n).get i∈C ∧ L.rank ((traceTail G a b n).get i)=L.rank b+i.val+1 := by
  intro n
  induction n with
  | zero =>
    intro a ha b hb hab hn
    simp [traceTail]
  | succ n ih =>
    intro a ha b hb hab hn
    obtain ⟨c,hc,hcR⟩ := L.onto (L.rank b+1) (by omega)
    rw [traceTail,next_exact L hi ha hb hc hab hcR.symm]
    obtain ⟨hlen,hord⟩ := ih b hb c hc hcR.symm (by omega)
    refine ⟨by simp [hlen],?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro hc hcR
    | succ i =>
      obtain ⟨hpos,hRank⟩ := hord i
      refine ⟨by simpa using hpos,?_⟩
      change L.rank ((traceTail G b c n).get i)=L.rank b+(i.val+1)+1
      omega

/-- A direct polynomial-size predicate on an ordered list: distinct vertices,
exact consecutive adjacency, and no external neighbors of internal vertices. -/
def ValidTrace (G : SimpleGraph V) (l : List V) : Prop :=
  l≠[] ∧ l.Nodup ∧
  (∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
  (∀ i : Fin l.length, 0<i.val → i.val+1<l.length →
    ∀ y : V, G.Adj (l.get i) y → y∈l.toFinset)

theorem valid_trace_thread {l : List V} (h : ValidTrace G l) :
    Thread G l.toFinset := by
  classical
  obtain ⟨hne,hnd,hadj,hinside⟩ := h
  have hc : l.toFinset.card=l.length := List.toFinset_card_of_nodup hnd
  have hnon : l.toFinset.Nonempty := by
    rw [←card_pos,hc]
    exact List.length_pos_iff.mpr hne
  have hRank (i : Fin l.length) : l.idxOf (l.get i)=i.val := List.get_idxOf hnd i
  have gets (x : V) (hx : x∈l.toFinset) : ∃ i : Fin l.length, l.get i=x :=
    List.mem_iff_get.mp (by simpa using hx)
  let L : LineOrder G l.toFinset := {
    rank := l.idxOf
    nonempty := hnon
    bounded := by
      intro x hx
      rw [hc]
      exact List.idxOf_lt_length_iff.mpr (by simpa using hx)
    onto := by
      intro i hi
      have hi' : i<l.length := by simpa [hc] using hi
      exact ⟨l.get ⟨i,hi'⟩,by simp,hRank ⟨i,hi'⟩⟩
    inj := by
      intro x hx y hy he
      obtain ⟨i,hi⟩ := gets x hx
      obtain ⟨j,hj⟩ := gets y hy
      have hEq : i=j := Fin.ext (by rw [←hRank i,←hRank j,hi,hj,he])
      exact hi.symm.trans (hEq ▸ hj)
    adj := by
      intro x hx y hy
      obtain ⟨i,hi⟩ := gets x hx
      obtain ⟨j,hj⟩ := gets y hy
      rw [←hi,←hj,hRank i,hRank j]
      exact hadj i j }
  refine ⟨L,?_⟩
  intro x hx h1 h2 y exy
  obtain ⟨i,hi⟩ := gets x hx
  have hRankEq : L.rank x=i.val := by
    change l.idxOf x=i.val
    rw [←hi]
    exact hRank i
  exact hinside i (by omega) (by omega) y (hi.symm ▸ exy)

theorem ordered_trace_exists {C : Finset V} (h : Thread G C) :
    ∃ a b : V, ∃ n < Fintype.card V,
      (codeTrace G a b n).length=C.card ∧
      ∃ L : LineOrder G C, (∀ x∈C, 0<L.rank x → L.rank x+1<C.card →
        ∀ y, G.Adj x y → y∈C) ∧
        ∀ i : Fin (codeTrace G a b n).length,
          (codeTrace G a b n).get i∈C ∧ L.rank ((codeTrace G a b n).get i)=i.val := by
  obtain ⟨L,hi⟩ := h
  have hp := card_pos.mpr L.nonempty
  have hc := card_le_univ C
  obtain ⟨a,ha,haR⟩ := L.onto 0 hp
  by_cases hsingle : C.card=1
  · refine ⟨a,a,0,by omega,by simp [codeTrace,hsingle],L,hi,?_⟩
    intro i
    have hzero : i.val=0 := by have := i.isLt; simp [codeTrace] at this; omega
    have hi0 : i=⟨0,by simp [codeTrace]⟩ := Fin.ext hzero
    subst i
    simp [codeTrace,ha,haR]
  · obtain ⟨b,hb,hbR⟩ := L.onto 1 (by omega)
    let k := C.card-2
    obtain ⟨hlen,hord⟩ := tail_ordered L hi k a ha b hb (by omega) (by dsimp [k]; omega)
    refine ⟨a,b,k+1,by dsimp [k]; omega,by simp [codeTrace,hlen]; dsimp [k]; omega,L,hi,?_⟩
    rw [codeTrace]
    intro i
    cases i using Fin.cases with
    | zero => simp [ha,haR]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [hb,hbR]
      | succ i =>
        obtain ⟨hc,hr⟩ := hord i
        refine ⟨by simpa using hc,?_⟩
        change L.rank ((traceTail G a b k).get i)=i.val+1+1
        omega

theorem thread_trace_exists {C : Finset V} (h : Thread G C) :
    ∃ a b : V, ∃ n < Fintype.card V,
      (codeTrace G a b n).toFinset=C ∧ ValidTrace G (codeTrace G a b n) := by
  obtain ⟨a,b,n,hn,hlen,L,hi,hord⟩ := ordered_trace_exists h
  let l := codeTrace G a b n
  have hl : l.toFinset=C := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show x∈l from by simpa using hx)
      exact hi ▸ (hord i).1
    · intro hx
      let i : Fin l.length := ⟨L.rank x,by rw [show l.length=C.card from hlen]; exact L.bounded x hx⟩
      have he := L.inj (l.get i) (hord i).1 x hx (hord i).2
      exact List.mem_toFinset.mpr (he ▸ List.get_mem l i)
  have hnon : l≠[] := by
    apply List.length_pos_iff.mp
    rw [show l.length=C.card from hlen]
    exact card_pos.mpr L.nonempty
  have hnd : l.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j he
    apply Fin.ext
    rw [←(hord i).2,←(hord j).2,he]
  refine ⟨a,b,n,hn,hl,hnon,hnd,?_,?_⟩
  · intro i j
    rw [L.adj _ (hord i).1 _ (hord j).1,(hord i).2,(hord j).2]
  · intro i h1 h2 y he
    have hc : y∈C := hi _ (hord i).1 (by rw [(hord i).2]; exact h1)
      (by rw [(hord i).2,←hlen]; exact h2) y he
    change y∈l.toFinset
    rwa [hl]

def ThreadChecked (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  ∃ a b : V, ∃ n < Fintype.card V, (codeTrace G a b n).toFinset=C ∧ ValidTrace G (codeTrace G a b n)

theorem thread_checked_iff {C : Finset V} : ThreadChecked G C ↔ Thread G C := by
  constructor
  · rintro ⟨a,b,n,hn,he,hv⟩
    exact he ▸ valid_trace_thread hv
  · exact thread_trace_exists

theorem recognition_trace (hG : G.Connected) :
    hNumber G<hcNumber G hG ↔
      ∃ U∈hubCandidates G, Hub G U ∧ 2≤(components G U).card ∧
      (components G U).card≤3 ∧ (∀ C∈components G U, ThreadChecked G C) ∧
      ¬BoundedFirst G U ∧
      ¬(∃ W∈threadCandidates G, Hub G W ∧ ThreadChecked G W ∧ W.card=U.card) := by
  simpa only [ThreadComponents,BoundedSecond,thread_checked_iff,and_assoc] using bounded_recognition hG

#print axioms HubEq.recognition_trace
end HubEq
