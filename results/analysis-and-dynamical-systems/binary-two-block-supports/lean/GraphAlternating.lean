import GraphCross
open Set Function
open scoped BigOperators
namespace BinaryTwoBlock

def oneN {α : Type*} (G : Graph α) (z : α) : Set α :=
  {h | h∈H G ∧ G z h=true}

theorem nested_neighbors {α : Type*} {G : Graph α} (hn : ¬Full G)
    {z z' : α} (hz : z∈R G) (hz' : z'∈R G) :
    oneN G z⊆oneN G z' ∨ oneN G z'⊆oneN G z := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h.1
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp h.2
  have hx0 : G z' x=false := by
    cases he : G z' x
    · rfl
    · exact False.elim (hx' ⟨hx.1,he⟩)
  have hy0 : G z y=false := by
    cases he : G z y
    · rfl
    · exact False.elim (hy' ⟨hy.1,he⟩)
  have hxrev : G x z'=false := (cross_symmetric hn hx.1 hz').trans hx0
  have hyrev : G y z=false := (cross_symmetric hn hy.1 hz).trans hy0
  apply hn
  apply full_out (S:={x,y,z,z'}) ⟨x,by simp⟩
  intro u hu b
  simp at hu
  rcases hu with hu|hu|hu|hu <;> subst u <;> cases b
  · exact ⟨z',by simp,hxrev⟩
  · exact ⟨x,by simp,hx.1⟩
  · exact ⟨z,by simp,hyrev⟩
  · exact ⟨y,by simp,hy.1⟩
  · exact ⟨z,by simp,hz⟩
  · exact ⟨x,by simp,hx.2⟩
  · exact ⟨z',by simp,hz'⟩
  · exact ⟨y,by simp,hy.2⟩

theorem universal_one {α : Type*} [Fintype α] {G : Graph α} (hn : ¬Full G)
    (hH : ∀ x∈H G,∀ y∈H G,G x y=true)
    (hR : ∀ x∈R G,∀ y∈R G,G x y=false)
    {h z : α} (hh : h∈H G) (hz : z∈R G) (hc : G z h=true) :
    ∃ hstar∈H G,∀ x, (∃ y,G x y=true)→G x hstar=true := by
  classical
  let N (z : α) : Finset α := Finset.univ.filter (fun h=>h∈oneN G z)
  have hN (z h : α) : h∈N z↔h∈oneN G z := by simp [N]
  let S : Finset α := Finset.univ.filter (fun z=>z∈R G ∧ (N z).Nonempty)
  have hS : S.Nonempty := ⟨z,by simp [S,hz]; exact ⟨h,(hN _ _).mpr ⟨hh,hc⟩⟩⟩
  obtain ⟨zstar,hzs,hmin⟩ := Finset.exists_min_image S (fun z=>(N z).card) hS
  have hz' : zstar∈R G ∧ (N zstar).Nonempty := by simpa [S] using hzs
  obtain ⟨hstar,hhstar⟩ := hz'.2
  have hh' := (hN _ _).mp hhstar
  refine ⟨hstar,hh'.1,?_⟩
  intro x ⟨y,hy⟩
  rcases H_or_R G x with hx|hx
  · exact hH x hx hstar hh'.1
  · have hyH : y∈H G := by
      rcases H_or_R G y with h|h
      · exact h
      · have he := hR _ hx _ h
        rw [hy] at he
        contradiction
    have hxs : x∈S := by
      simp [S,hx]
      exact ⟨y,(hN _ _).mpr ⟨hyH,hy⟩⟩
    have hsub : N zstar⊆N x := by
      rcases nested_neighbors hn hz'.1 hx with h|h
      · exact fun a ha=>(hN _ _).mpr (h ((hN _ _).mp ha))
      · have hhsub : N x⊆N zstar := fun a ha=>(hN _ _).mpr (h ((hN _ _).mp ha))
        have he := Finset.eq_of_subset_of_card_le hhsub (hmin x hxs)
        rw [he]
    exact ((hN _ _).mp (hsub hhstar)).2

theorem symmetric_graph {α : Type*} {G : Graph α} (hn : ¬Full G)
    (hH : ∀ x∈H G,∀ y∈H G,G x y=true)
    (hR : ∀ x∈R G,∀ y∈R G,G x y=false) : ∀ x y,G x y=G y x := by
  intro x y
  rcases H_or_R G x with hx|hx <;> rcases H_or_R G y with hy|hy
  · rw [hH x hx y hy,hH y hy x hx]
  · exact cross_symmetric hn hx hy
  · exact (cross_symmetric hn hy hx).symm
  · rw [hR x hx y hy,hR y hy x hx]

theorem universal_both {α : Type*} [Fintype α] {G : Graph α} (hn : ¬Full G)
    {h z h' z' : α} (hh : h∈H G) (hz : z∈R G) (hc1 : G h z=true)
    (hh' : h'∈H G) (hz' : z'∈R G) (hc0 : G h' z'=false) :
    (∀ x y,G x y=G y x) ∧ (∀ b : Bool,∃ v,∀ x,(∃ y,G x y=b)→G x v=b) := by
  have hH (x : α) (hx : x∈H G) (y : α) (hy : y∈H G) : G x y=true :=
    internal_H_one hn hh' hz' hc0 hx hy
  have hR (x : α) (hx : x∈R G) (y : α) (hy : y∈R G) : G x y=false :=
    internal_R_zero hn hh hz hc1 hx hy
  refine ⟨symmetric_graph hn hH hR,?_⟩
  intro b
  cases b
  · have hn' : ¬Full (flipGraph G) := fun hf=>hn (fun w=>(flipReadable G w).mp (hf (swap w)))
    have hhFlip : ∀ x∈H (flipGraph G),∀ y∈H (flipGraph G),flipGraph G x y=true := by
      intro x hx y hy
      rw [flip_H] at hx hy
      simp [flipGraph,hR _ hx _ hy]
    have hzFlip : ∀ x∈R (flipGraph G),∀ y∈R (flipGraph G),flipGraph G x y=false := by
      intro x hx y hy
      rw [flip_R] at hx hy
      simp [flipGraph,hH _ hx _ hy]
    obtain ⟨v,_,hv⟩ := universal_one hn' hhFlip hzFlip
      (show z'∈H (flipGraph G) by rwa [flip_H])
      (show h'∈R (flipGraph G) by rwa [flip_R]) (by simp [flipGraph,hc0])
    refine ⟨v,?_⟩
    intro x ⟨y,hy⟩
    have h := hv x ⟨y,by simp [flipGraph,hy]⟩
    cases he : G x v <;> simp_all [flipGraph]
  · obtain ⟨v,_,hv⟩ := universal_one hn hH hR hh hz ((cross_symmetric hn hh hz).symm.trans hc1)
    exact ⟨v,hv⟩

theorem minimal_missing_subword {α : Type*} {G : Graph α} {w : Word} (hw : ¬Readable G w) :
    ∃ v,Contains w v ∧ MinimalMissing (Readable G) v := by
  classical
  have hex : ∃ n : ℕ,∃ v,Contains w v ∧ v.length=n ∧ ¬Readable G v :=
    ⟨w.length,w,contains_refl _,rfl,hw⟩
  obtain ⟨v,hv,hlen,hn⟩ := Nat.find_spec hex
  refine ⟨v,hv,hn,?_⟩
  intro q hq hlt
  by_contra hq'
  apply Nat.find_min hex (show q.length<Nat.find hex by omega)
  exact ⟨q,contains_trans hv hq,rfl,hq'⟩

theorem no_double_minimal {α : Type*} {G : Graph α} (hsym : ∀ x y,G x y=G y x)
    (huniv : ∀ b : Bool,∃ v,∀ x,(∃ y,G x y=b)→G x v=b)
    {w : Word} (hw : MinimalMissing (Readable G) w) (b : Bool) :
    ¬Contains w [b,b] := by
  rintro ⟨p,s,rfl⟩
  have hp : Readable G (p++[b]) := hw.2 _ ⟨[],[b]++s,by simp [List.append_assoc]⟩ (by simp)
  have hs : Readable G ([b]++s) := hw.2 _ ⟨p++[b],[],by simp [List.append_assoc]⟩ (by simp; omega)
  obtain ⟨x,t,hpre⟩ := hp
  obtain ⟨u,hP,hb⟩ := (walk_append_iff _ _ _ _).mp hpre
  obtain ⟨z,y,hsuf⟩ := hs
  obtain ⟨v,h1,hS⟩ := (walk_append_iff _ _ _ _).mp hsuf
  have h1' : G z v=b := by obtain ⟨_,q,e,hq⟩ := h1; rw [hq.1] at e; exact e
  have hb' : G u t=b := by obtain ⟨_,q,e,hq⟩ := hb; rw [hq.1] at e; exact e
  obtain ⟨a,ha⟩ := huniv b
  have he1 := ha u ⟨t,hb'⟩
  have he2 : G a v=b := (hsym _ _).trans (ha v ⟨z,(hsym _ _).trans h1'⟩)
  apply hw.1
  refine ⟨x,y,?_⟩
  have hdouble := walk_append (walk_single (mem_univ _) (mem_univ _) he1)
    (walk_single (mem_univ _) (mem_univ _) he2)
  exact walk_append (walk_append hP hdouble) hS

theorem minimal_start_forces {α : Type*} {G : Graph α} {b : Bool} {v : Word}
    (hw : MinimalMissing (Readable G) (b::v)) :
    ∃ x,∀ y,G y x= !b := by
  have hv : Readable G v := hw.2 _ ⟨[b],[],by simp⟩ (by simp)
  obtain ⟨x,z,hxz⟩ := hv
  refine ⟨x,?_⟩
  intro y
  have he : G y x≠b := fun h=>hw.1 ⟨y,z,mem_univ _,x,h,hxz⟩
  cases b <;> cases h : G y x <;> simp_all

theorem minimal_end_forces {α : Type*} {G : Graph α} {b : Bool} {v : Word}
    (hw : MinimalMissing (Readable G) (v++[b])) :
    ∃ y,∀ x,G y x= !b := by
  have hv : Readable G v := hw.2 _ ⟨[],[b],by simp⟩ (by simp)
  obtain ⟨z,y,hzy⟩ := hv
  refine ⟨y,?_⟩
  intro x
  have he : G y x≠b := fun h=>hw.1 ⟨z,x,walk_append hzy (walk_single (mem_univ _) (mem_univ _) h)⟩
  cases b <;> cases h : G y x <;> simp_all

theorem same_start_end_of_minimal {α : Type*} {G : Graph α} {b c : Bool} {v q : Word}
    (hw : MinimalMissing (Readable G) (b::v)) (hq : MinimalMissing (Readable G) (q++[c])) :
    b=c := by
  obtain ⟨x,hx⟩ := minimal_start_forces hw
  obtain ⟨y,hy⟩ := minimal_end_forces hq
  have he := (hx y).symm.trans (hy x)
  cases b <;> cases c <;> simp_all

def altFrom (b : Bool) : ℕ→Word
| 0=>[b]
| a+1=>b::(!b)::altFrom b a
theorem altFrom_true (a : ℕ) : altFrom true a=alt a := by
  induction a with
  | zero=>rfl
  | succ a ih=>simp [altFrom,alt,ih]
theorem altFrom_false (a : ℕ) : altFrom false a=swap (alt a) := by
  induction a with
  | zero=>rfl
  | succ a ih=>simp [altFrom,alt,ih]

theorem alternating_form {w : Word} {b : Bool}
    (hfirst : ∃ v,w=b::v) (hlast : w.getLast?=some b)
    (hno : ∀ c : Bool,¬Contains w [c,c]) : ∃ a, w=altFrom b a := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih=>
    obtain ⟨v,rfl⟩ := hfirst
    cases v with
    | nil=>exact ⟨0,rfl⟩
    | cons c v=>
      have hcb : c= !b := by
        cases b <;> cases c <;> try rfl
        all_goals exact False.elim (hno _ ⟨[],v,rfl⟩)
      subst c
      cases v with
      | nil=>cases b <;> simp at hlast
      | cons d v=>
        have hdb : d=b := by
          have hne : d≠ !b := fun he=>hno (!b) ⟨[b],v,by rw [he]; rfl⟩
          cases b <;> cases d <;> simp_all
        subst d
        have hsub : Contains (b::(!b)::b::v) (b::v) := ⟨[b,!b],[],by simp⟩
        have hno' : ∀ c,¬Contains (b::v) [c,c] := fun c h=>hno c (contains_trans hsub h)
        have hlast' : (b::v).getLast?=some b := by simpa using hlast
        obtain ⟨a,ha⟩ := ih (b::v).length (by simp at hlen ⊢; omega)
          ⟨v,rfl⟩ hlast' hno' rfl
        exact ⟨a+1,by change b::(!b)::(b::v)=b::(!b)::altFrom b a; rw [ha]⟩

theorem end_decomposition {w : Word} (hw : w≠[]) : ∃ v b,w=v++[b] := by
  induction w using List.reverseRecOn with
  | nil=>contradiction
  | append_singleton w b ih=>exact ⟨w,b,rfl⟩

theorem altFrom_contains (b : Bool) {a n : ℕ} (h : a≤n) :
    Contains (altFrom b n) (altFrom b a) := by
  cases b
  · rw [altFrom_false,altFrom_false,contains_swap_iff]
    exact alt_contains h
  · rw [altFrom_true,altFrom_true]
    exact alt_contains h

theorem altFrom_form_of_minimal {α : Type*} [Nonempty α] {G : Graph α}
    (hsym : ∀ x y,G x y=G y x) (huniv : ∀ b : Bool,∃ v,∀ x,(∃ y,G x y=b)→G x v=b)
    {w : Word} (hw : MinimalMissing (Readable G) w) :
    ∃ b a,w=altFrom b a ∧ (∃ v,w=b::v) ∧ (∃ u,w=u++[b]) := by
  have hn : w≠[] := by rintro rfl; exact hw.1 (empty_readable G)
  obtain ⟨q,c,hq⟩ := end_decomposition hn
  cases w with
  | nil=>contradiction
  | cons b v=>
    have hbc : b=c := same_start_end_of_minimal hw (hq ▸ hw)
    subst c
    have hl : (b::v).getLast?=some b := by rw [hq,List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    obtain ⟨a,ha⟩ := alternating_form ⟨v,rfl⟩ hl (no_double_minimal hsym huniv hw)
    exact ⟨b,a,ha,⟨v,rfl⟩,⟨q,hq⟩⟩

theorem alternating_language {α : Type*} [Fintype α] [Nonempty α] {G : Graph α} (hn : ¬Full G)
    {h z h' z' : α} (hh : h∈H G) (hz : z∈R G) (hc1 : G h z=true)
    (hh' : h'∈H G) (hz' : z'∈R G) (hc0 : G h' z'=false) :
    ∃ b a,0<a ∧ ∀ w,Readable G w ↔ ¬Contains w (altFrom b a) := by
  obtain ⟨hsym,huniv⟩ := universal_both hn hh hz hc1 hh' hz' hc0
  obtain ⟨w,hw⟩ := not_forall.mp (show ¬∀ w,Readable G w from hn)
  obtain ⟨v,hcv,hv⟩ := minimal_missing_subword hw
  obtain ⟨b,a,he,⟨vp,hp⟩,⟨vs,hs⟩⟩ := altFrom_form_of_minimal hsym huniv hv
  have ha : 0<a := by
    by_contra! ha0
    have h0 : a=0 := by omega
    rw [h0] at he
    have hv' : Readable G v := by
      rw [he]
      cases b
      · exact ⟨z,z,walk_single (mem_univ _) (mem_univ _) hz⟩
      · exact ⟨h,h,walk_single (mem_univ _) (mem_univ _) hh⟩
    exact hv.1 hv'
  refine ⟨b,a,ha,?_⟩
  intro word
  constructor
  · intro hread hc
    exact hv.1 (readable_contained hread (he.symm ▸ hc))
  · intro havoid
    by_contra hmissing
    obtain ⟨q,hcq,hq⟩ := minimal_missing_subword hmissing
    obtain ⟨c,k,hqeq,⟨qp,hqp⟩,⟨qs,hqs⟩⟩ := altFrom_form_of_minimal hsym huniv hq
    have hbc := same_start_end_of_minimal (hp ▸ hv) (hqs ▸ hq)
    subst c
    rcases le_total a k with h|h
    · exact havoid (contains_trans hcq (hqeq.symm ▸ altFrom_contains b h))
    · have hcont : Contains v q := he.symm ▸ hqeq.symm ▸ altFrom_contains b h
      have hlen : q.length≤v.length := contains_length hcont
      by_cases hl : q.length=v.length
      · have hh := contains_eq_of_length hcont hl
        have hqv : q=altFrom b a := hh.trans he
        exact havoid (hqv ▸ hcq)
      · exact hq.1 (hv.2 q hcont (lt_of_le_of_ne hlen hl))

#print axioms alternating_language
end BinaryTwoBlock
