import Core
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open Finset
namespace Blockwise
lemma seg_card {n a l : ℕ} (h : a+l≤n) : (seg n a l).card=l := by
  let f : Fin l → Fin n := fun i=>⟨a+i.val,by have := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Fin.ext
    have e := congrArg Fin.val he
    change a+x.val=a+y.val at e
    omega
  have H : (univ : Finset (Fin l)).image f = seg n a l := by
    ext x
    simp only [mem_image,mem_univ,true_and,mem_seg]
    constructor
    · rintro ⟨i,rfl⟩
      change a≤a+i.val ∧ a+i.val<a+l
      exact ⟨by omega,by have := i.isLt; omega⟩
    · rintro ⟨ha,hb⟩
      refine ⟨⟨x.val-a,by omega⟩,?_⟩
      apply Fin.ext
      change a+(x.val-a)=x.val
      omega
  rw [←H,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
lemma seg_disjoint {n a b l m : ℕ} (h : a+l≤b) :
    Disjoint (seg n a l) (seg n b m) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [mem_seg] at hx hy; omega

lemma Shape.pos_gap {n : ℕ} (s : Shape n) {i j : Fin s.k} (h : i<j) :
    s.posStart i+s.len i ≤ s.posStart j := by
  classical
  unfold Shape.posStart
  have hh (t : Fin s.k) :
      (if t.val<i.val then s.len t else 0)+(if t=i then s.len t else 0) ≤
      (if t.val<j.val then s.len t else 0) := by
    by_cases e:t=i
    · subst t
      simp only [lt_self_iff_false,if_false,if_true,zero_add]
      exact le_of_eq (if_pos h).symm
    · by_cases a:t<i
      · have b : t<j := a.trans h
        simp [a,b,e]
      · simp [a,e]
  calc
    _ = ∑ t : Fin s.k, ((if t.val<i.val then s.len t else 0)+(if t=i then s.len t else 0)) := by
      rw [sum_add_distrib,Finset.sum_ite_eq']
      simp
    _ ≤ _ := sum_le_sum (fun t _=>hh t)
lemma Shape.disjoint {n : ℕ} (s : Shape n) {i j : Fin s.k} (h : i≠j) :
    Disjoint (seg n (s.posStart i) (s.len i)) (seg n (s.posStart j) (s.len j)) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact seg_disjoint (s.pos_gap h)
  · exact (seg_disjoint (s.pos_gap h)).symm

lemma prefix_one {k : ℕ} (i : Fin k) :
    (∑ j : Fin k, if j.val<i.val then (1:ℕ) else 0)=i.val := by
  have H : (univ : Finset (Fin k)).filter (fun a=>a.val<i.val)=Finset.Iio i := by
    ext x; simp
  rw [←Finset.sum_filter,H,Finset.sum_const,Fin.card_Iio]
  simp
lemma Shape.pos_one {n : ℕ} (s : Shape n) (h : ∀ i,s.len i=1) (i : Fin s.k) :
    s.posStart i=i.val := by simp only [Shape.posStart,h,prefix_one]
lemma Shape.val_one {n : ℕ} (s : Shape n) (h : ∀ i,s.len i=1) (p : Perm s.k) (i : Fin s.k) :
    s.valStart p i=(p i).val := by
  simp only [Shape.valStart,h]
  rw [Equiv.sum_comp p (fun j => if j.val<(p i).val then (1:ℕ) else 0),prefix_one]
lemma singleton_eval {n : ℕ} (r : Root n) (p : Perm n) (hr : Inflates r p)
    (h : ∀ i,r.1.len i=1) (i : Fin r.1.k) (u : Fin n) (hu : u.val=i.val) :
    (p u).val = (r.2.1.val i).val := by
  let x : Fin (r.1.len i) := ⟨0,by rw [h]; omega⟩
  have H := hr.2 i x u (by rw [r.1.pos_one h]; simpa [x] using hu)
  rw [r.1.val_one h] at H
  have B := ((r.2.2 i).val x).isLt
  have B' := B.trans_le (le_of_eq (h i))
  omega
lemma all_singletons {n : ℕ} (r : Root n) (p : Perm n) (hr : Inflates r p)
    (h : ∀ i,r.1.len i=1) : Simple p := by
  rcases r with ⟨⟨k,hk,L,ha,ht⟩,sk,ch⟩
  change ∀ i,L i=1 at h
  have e : k=n := by simpa [h] using ht
  cases e
  let s : Shape n := ⟨n,hk,L,ha,ht⟩
  let r : Root n := ⟨s,sk,ch⟩
  change Inflates r p at hr
  have E : p=sk.val := by
    apply Equiv.ext
    intro x
    apply Fin.ext
    exact singleton_eval r p hr h x x rfl
  rw [E]
  exact sk.property
lemma bad_has_child {n : ℕ} (r : Root n) (p : Perm n) (hr : Inflates r p)
    (h : ¬Simple p) : ∃ i, 1 < r.1.len i := by
  by_contra! h0
  apply h
  exact all_singletons r p hr (fun i=>by have := r.1.pos i; have := h0 i; omega)

def singletonShape (n : ℕ) (hn : 4≤n) : Shape n where
  k := n
  hk := hn
  len := fun _=>1
  allowed := fun _=>Or.inl rfl
  total := by simp
def singletonRoot {n : ℕ} (hn : 4≤n) (p : SimpPerm n) : Root n :=
  ⟨singletonShape n hn,p,fun _ => ⟨Equiv.refl _,bw_one _⟩⟩
lemma simple_subset {n : ℕ} (I : RootInput) (hn : 4≤n) (p : Perm n) (hs : Simple p) : BW p := by
  let r : Root n := singletonRoot hn ⟨p,hs⟩
  have H : (I.equiv n hn r).val=p := by
    apply Equiv.ext
    intro x
    apply Fin.ext
    exact singleton_eval r _ (I.inflate n hn r) (fun _=>rfl) x x rfl
  rw [←H]
  exact (I.equiv n hn r).property
lemma rc_eq {n : ℕ} (I : RootInput) (hn : 4≤n) : rc n=wc n-sc n := by
  let e : {p : BWPerm n // Simple p.val} ≃ SimpPerm n := {
    toFun := fun p=>⟨p.val.val,p.property⟩
    invFun := fun p=>⟨⟨p.val,simple_subset I hn _ p.property⟩,p.property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  let f : {p : BWPerm n // ¬Simple p.val} ≃ BadPerm n := {
    toFun := fun p=>⟨p.val.val,p.val.property,p.property⟩
    invFun := fun p=>⟨⟨p.val,p.property.1⟩,p.property.2⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  have H := Fintype.card_subtype_compl (fun p : BWPerm n=>Simple p.val)
  rw [Fintype.card_congr e,Fintype.card_congr f] at H
  exact H
lemma sc_le_wc {n : ℕ} (I : RootInput) (hn : 4≤n) : sc n≤wc n := by
  exact Fintype.card_subtype_mono Simple BW (simple_subset I hn)
end Blockwise
