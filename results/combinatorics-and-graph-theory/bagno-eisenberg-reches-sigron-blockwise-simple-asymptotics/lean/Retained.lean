import Classify
import Events
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
namespace Blockwise
open Finset
noncomputable section
lemma kind_range {n : ℕ} (hn : 20≤n) (r : Root n) (u : Fin 6) :
    Kind r.1 u ↔ r ∈ Set.range (famRoot (code_k hn u) (code_l hn u) (code_sum hn u)) := by
  rw [famRoot_iff]
  constructor
  · intro h
    obtain ⟨hl,_⟩ := shape_uniform r.1 (code_l hn u) h.2.2
    exact ⟨h.1,support r.1,h.2.1,hl⟩
  · rintro ⟨hk,U,hU,hL⟩
    have H : support r.1=U := by
      ext i
      rw [mem_support,hL]
      by_cases hi:i∈U <;> simp [hi]
      have := code_l hn u
      omega
    refine ⟨hk,by rw [H,hU],?_⟩
    intro i hi
    rw [H] at hi
    rw [hL,if_pos hi]
abbrev Params {n : ℕ} (hn : 20≤n) (u : Fin 6) :=
  Family (code_k hn u) (code_l hn u) (code_sum hn u)
def goodMap (I : RootInput) {n : ℕ} (hn : 20≤n) (u : Fin 6)
    (x : Params hn u) : Perm n :=
  (I.equiv n (by omega) (famRoot (code_k hn u) (code_l hn u) (code_sum hn u) x)).val
def goodSet (I : RootInput) {n : ℕ} (hn : 20≤n) (u : Fin 6) : Finset (Perm n) := by
  classical
  exact univ.image (goodMap I hn u)
def goodUnion (I : RootInput) {n : ℕ} (hn : 20≤n) : Finset (Perm n) := by
  classical
  exact (univ : Finset (Fin 6)).biUnion (goodSet I hn)
def badSet (n : ℕ) : Finset (Perm n) := univ.filter (fun p=>BW p ∧ ¬Simple p)
lemma badSet_card (n : ℕ) : (badSet n).card=rc n := by
  exact (Fintype.card_subtype (fun p : Perm n=>BW p∧¬Simple p)).symm
lemma goodMap_inj (I : RootInput) {n : ℕ} (hn : 20≤n) (u : Fin 6) :
    Function.Injective (goodMap I hn u) := by
  intro x y he
  apply famRoot_inj (code_k hn u) (code_l hn u) (code_sum hn u)
  apply (I.equiv n (by omega)).injective
  apply Subtype.ext
  exact he
lemma goodSet_card (I : RootInput) {n : ℕ} (hn : 20≤n) (u : Fin 6) :
    (goodSet I hn u).card=(arity n u).choose (multiplicity n u) *
      (sc (arity n u)*wc (large n u)^(multiplicity n u)) := by
  rw [goodSet,card_image_of_injective _ (goodMap_inj I hn u),card_univ,family_card]
lemma goodSet_mem_iff (I : RootInput) {n : ℕ} (hn : 20≤n) (u : Fin 6) (p : BWPerm n) :
    p.val ∈ goodSet I hn u ↔ Kind ((I.equiv n (by omega)).symm p).1 u := by
  classical
  rw [kind_range hn]
  constructor
  · intro h
    obtain ⟨x,_,e⟩ := mem_image.mp h
    refine ⟨x,?_⟩
    apply (I.equiv n (by omega)).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact e
  · rintro ⟨x,hx⟩
    apply mem_image.mpr
    refine ⟨x,mem_univ _,?_⟩
    unfold goodMap
    rw [hx,Equiv.apply_symm_apply]
lemma goodSet_subset (I : RootInput) {n : ℕ} (hn : 20≤n) (u : Fin 6) :
    goodSet I hn u ⊆ badSet n := by
  classical
  intro p hp
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  let r := famRoot (code_k hn u) (code_l hn u) (code_sum hn u) x
  have K : Kind r.1 u := (kind_range hn r u).mpr ⟨x,rfl⟩
  have H : (support r.1).Nonempty := Finset.card_pos.mp (by rw [K.2.1]; exact code_d u)
  obtain ⟨i,hi⟩ := H
  exact mem_filter.mpr ⟨mem_univ _,(I.equiv n (by omega) r).property,
    root_bad I (by omega) r ⟨i,(mem_support _ _).mp hi⟩⟩
lemma goodSet_disjoint (I : RootInput) {n : ℕ} (hn : 20≤n) {u v : Fin 6} (hne : u≠v) :
    Disjoint (goodSet I hn u) (goodSet I hn v) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have bw := (mem_filter.mp (goodSet_subset I hn u hp)).2.1
  let x : BWPerm n := ⟨p,bw⟩
  have hu := (goodSet_mem_iff I hn u x).mp hp
  have hv := (goodSet_mem_iff I hn v x).mp hq
  exact hne (kind_unique hn _ hu hv)
lemma goodUnion_subset (I : RootInput) {n : ℕ} (hn : 20≤n) :
    goodUnion I hn ⊆ badSet n := by
  intro p hp
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hp
  exact goodSet_subset I hn u hu
lemma goodUnion_card (I : RootInput) {n : ℕ} (hn : 20≤n) :
    (goodUnion I hn).card = ∑ u : Fin 6, (arity n u).choose (multiplicity n u) *
      (sc (arity n u)*wc (large n u)^(multiplicity n u)) := by
  unfold goodUnion
  rw [card_biUnion]
  · exact sum_congr rfl (fun u _=>goodSet_card I hn u)
  · intro a _ b _ h; exact goodSet_disjoint I hn h
lemma bad_covered (I : RootInput) {n : ℕ} (hn : 20≤n) :
    badSet n ⊆ goodUnion I hn ∪ errorSet n := by
  classical
  intro p hp
  obtain ⟨hBW,hbad⟩ := (mem_filter.mp hp).2
  let P : BWPerm n := ⟨p,hBW⟩
  let r := (I.equiv n (by omega)).symm P
  have hr : Inflates r p := by simpa [r,P] using I.inflate n (by omega) r
  have ex := bad_has_child r p hr hbad
  rcases classify hn r.1 ex with good|mid|pair|triple
  · obtain ⟨u,hu⟩ := good
    apply mem_union.mpr; left
    exact mem_biUnion.mpr ⟨u,mem_univ _,(goodSet_mem_iff I hn u P).mpr hu⟩
  · obtain ⟨i,h1,h2⟩ := mid
    apply mem_union.mpr; right
    apply mem_union.mpr; left
    apply mem_union.mpr; left
    exact mem_biUnion.mpr ⟨r.1.len i,mem_Icc.mpr ⟨h1,h2⟩,event_single (hr.1 i)⟩
  · obtain ⟨i,j,hij,hi1,hi2,hj1,hj2,h9⟩ := pair
    apply mem_union.mpr; right
    apply mem_union.mpr; left
    apply mem_union.mpr; right
    refine mem_biUnion.mpr ⟨(r.1.len i,r.1.len j),?_,?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi1,hi2⟩,mem_Icc.mpr ⟨hj1,hj2⟩⟩,h9⟩
    · exact event_pair p _ _ _ _ _ _ (hr.1 i) (hr.1 j) (r.1.disjoint hij)
  · obtain ⟨i,j,l,hij,hil,hjl,hi,hj,hl⟩ := triple
    apply mem_union.mpr; right
    apply mem_union.mpr; right
    let f : Fin 3 → Fin r.1.k := fun u=>if u=0 then i else if u=1 then j else l
    have hlen (u : Fin 3) : r.1.len (f u)=4 := by fin_cases u <;> simp [f,hi,hj,hl]
    refine event_triple p (fun u=>r.1.posStart (f u)) (fun u=>r.1.valStart r.2.1.val (f u)) ?_ ?_
    · intro a _ b _ ne
      have hh : f a≠f b := by
        fin_cases a <;> fin_cases b <;> simp_all [f,hij,hil,hjl,Ne.symm hij,Ne.symm hil,Ne.symm hjl]
      simpa only [hlen,Function.onFun] using r.1.disjoint hh
    · intro u; simpa only [hlen u] using hr.1 (f u)
lemma wc_small {n : ℕ} (I : RootInput) (h1 : 4≤n) (h2 : n≤6) : wc n=sc n := by
  have empty : IsEmpty (BadPerm n) := by
    constructor
    intro p
    let r := (I.equiv n h1).symm ⟨p.val,p.property.1⟩
    have hr : Inflates r p.val := by simpa [r] using I.inflate n h1 r
    obtain ⟨i,hi⟩ := bad_has_child r _ hr p.property.2
    have H := r.1.length_bound i
    rcases r.1.allowed i with h|h <;> omega
  letI := empty
  have eq := rc_eq I h1
  have e : rc n=0 := Fintype.card_eq_zero
  have le := sc_le_wc I h1
  omega
/-- The exact retained six counts, before division by n!. -/
def sixCount (n : ℕ) : ℕ :=
  2*(n-3)*sc (n-3)+6*(n-4)*sc (n-4)+46*(n-5)*sc (n-5)+
  4*(n-6).choose 2*sc (n-6)+8*wc (n-3)+30*wc (n-4)
lemma count_six (I : RootInput) {n : ℕ} (hn : 20≤n)
    (h4 : sc 4=2) (h5 : sc 5=6) (h6 : sc 6=46) :
    (goodUnion I hn).card = sixCount n := by
  rw [goodUnion_card]
  have w4 := (wc_small I (by decide : 4≤4) (by decide : 4≤6)).trans h4
  have w5 := (wc_small I (by decide : 4≤5) (by decide : 5≤6)).trans h5
  have w6 := (wc_small I (by decide : 4≤6) (by decide : 6≤6)).trans h6
  simp [Fin.sum_univ_succ,arity,multiplicity,large,shapeCode,h4,h5,h6,w4,w5,w6,sixCount] <;> ring
lemma reduction (I : RootInput) {n : ℕ} (hn : 20≤n)
    (h4 : sc 4=2) (h5 : sc 5=6) (h6 : sc 6=46) :
    sixCount n≤rc n ∧ rc n≤sixCount n+(errorSet n).card := by
  have h := count_six I hn h4 h5 h6
  rw [←badSet_card,←h]
  exact ⟨card_le_card (goodUnion_subset I hn), (card_le_card (bad_covered I hn)).trans (card_union_le _ _)⟩
end
end Blockwise
