import Hits
import Prefix
import Mathlib.Data.List.Range
namespace RationalSeq
open Set Filter Topology
open PrefixGate
noncomputable section
def seen (x : Arr) (j s : ℕ) : Prop := ∃ k, k<s ∧ x j k=true
def row (x : Arr) (j s : ℕ) : W := by
  classical
  exact if h : seen x j s then List.replicate (Nat.find h+1) false else [true]
def trueRow (x : Arr) (j : ℕ) : W := by
  classical
  exact if h : ∃ k, x j k=true then List.replicate (Nat.find h+1) false else [true]
lemma row_eq_hit (x : Arr) (j s : ℕ) (h : seen x j s) :
    row x j s = List.replicate (Nat.find h+1) false := by simp [row,h]
lemma row_eq_miss (x : Arr) (j s : ℕ) (h : ¬seen x j s) :
    row x j s = [true] := by simp [row,h]
lemma trueRow_eq_hit (x : Arr) (j : ℕ) (h : ∃ k,x j k=true) :
    trueRow x j = List.replicate (Nat.find h+1) false := by simp [trueRow,h]
lemma trueRow_eq_miss (x : Arr) (j : ℕ) (h : ¬∃ k,x j k=true) :
    trueRow x j = [true] := by simp [trueRow,h]
lemma row_same {x y : Arr} {j N s : ℕ} (hN : N≤s)
    (hxy : ∀ k<N, y j k=x j k) (h : seen x j N) : row y j s = row x j N := by
  have hk := Nat.find_spec h
  have hy : seen y j s := ⟨Nat.find h,hk.1.trans_le hN,(hxy _ hk.1).trans hk.2⟩
  have h1 : Nat.find hy≤Nat.find h := Nat.find_min' hy ⟨hk.1.trans_le hN,(hxy _ hk.1).trans hk.2⟩
  have h2 : Nat.find hy<N := h1.trans_lt hk.1
  have hh := Nat.find_spec hy
  have h3 : Nat.find h≤Nat.find hy := Nat.find_min' h ⟨h2,(hxy _ h2).symm.trans hh.2⟩
  rw [row_eq_hit _ _ _ hy,row_eq_hit _ _ _ h,le_antisymm h1 h3]
lemma row_late {x y : Arr} {j N s : ℕ} (hxy : ∀ k<N, y j k=x j k)
    (h : ¬seen x j N) : row y j s = [true] ∨ ∃ m≥N, row y j s = List.replicate m false := by
  by_cases hy : seen y j s
  · have hh := Nat.find_spec hy
    have H : N≤Nat.find hy := by
      by_contra! hlt
      exact h ⟨_,hlt,(hxy _ hlt).symm.trans hh.2⟩
    exact Or.inr ⟨Nat.find hy+1,by omega,row_eq_hit _ _ _ hy⟩
  · exact Or.inl (row_eq_miss _ _ _ hy)
lemma row_eventually (x : Arr) (j : ℕ) :
    ∀ᶠ s in atTop, row x j s = trueRow x j := by
  by_cases hx : ∃ k,x j k=true
  · rw [eventually_atTop]
    refine ⟨Nat.find hx+1,?_⟩
    intro s hs
    have H := Nat.find_spec hx
    have h : seen x j s := ⟨Nat.find hx,by omega,H⟩
    have h1 : Nat.find h≤Nat.find hx := Nat.find_min' h ⟨by omega,H⟩
    have h2 : Nat.find hx≤Nat.find h := Nat.find_min' hx (Nat.find_spec h).2
    rw [row_eq_hit _ _ _ h,trueRow_eq_hit _ _ hx,le_antisymm h1 h2]
  · exact Eventually.of_forall fun s => by
      rw [trueRow_eq_miss _ _ hx,row_eq_miss _ _ _ (by rintro ⟨k,_,hk⟩; exact hx ⟨k,hk⟩)]
lemma row_length_pos (x : Arr) (j s : ℕ) : 0 < (row x j s).length := by
  by_cases h : seen x j s
  · rw [row_eq_hit _ _ _ h]; simp
  · rw [row_eq_miss _ _ _ h]; decide
lemma trueRow_length_pos (x : Arr) (j : ℕ) : 0 < (trueRow x j).length := by
  by_cases h : ∃ k,x j k=true
  · rw [trueRow_eq_hit _ _ h]; simp
  · rw [trueRow_eq_miss _ _ h]; decide

def block (x : Arr) (z : C) (s t : ℕ) : W :=
  if z t then List.replicate (t+1) false ++ row x (hits z t) s else []
def trueBlock (x : Arr) (z : C) (t : ℕ) : W :=
  if z t then List.replicate (t+1) false ++ trueRow x (hits z t) else []
def word (x : Arr) (z : C) (s : ℕ) : W :=
  (List.range s).flatMap (block x z s) ++ [true]
def pre (x : Arr) (z : C) (s : ℕ) : W := (List.range s).flatMap (trueBlock x z)
def offset (x : Arr) (z : C) (t : ℕ) : ℕ := (pre x z t).length
lemma hits_same {z v : C} {N t : ℕ} (h : ∀ k<N,v k=z k) (ht : t≤N) : hits v t=hits z t := by
  unfold hits
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases hk:k<t
  · rw [h k (hk.trans_le ht)]
  · simp [hk]
lemma block_same_before {x y : Arr} {z v : C} {N s t : ℕ} (hs : s≤N)
    (hxy : ∀ j<N,∀ k<N,y j k=x j k) (hz : ∀ k<N,v k=z k) (ht:t<s) :
    block y v s t = block x z s t := by
  have H := hits_same hz (by omega : t≤N)
  have hj : hits z t < N := (hits_le z t).trans_lt (by omega)
  simp only [block,hz t (by omega),H]
  split_ifs with h
  · congr 1
    by_cases hx : seen x (hits z t) s
    · exact row_same le_rfl (fun k hk=>hxy _ hj k (hk.trans_le hs)) hx
    · have hY : ¬seen y (hits z t) s := by
        rintro ⟨k,hk,hy⟩
        exact hx ⟨k,hk,(hxy _ hj k (hk.trans_le hs)).symm.trans hy⟩
      rw [row_eq_miss _ _ _ hY,row_eq_miss _ _ _ hx]
  · rfl
lemma word_same_before {x y : Arr} {z v : C} {N s : ℕ} (hs:s≤N)
    (hxy : ∀ j<N,∀ k<N,y j k=x j k) (hz : ∀ k<N,v k=z k) :
    word y v s = word x z s := by
  unfold word
  rw [List.flatMap_congr (fun t ht=>block_same_before hs hxy hz (by simpa using ht))]
lemma flat_cut (f : ℕ→W) (N s : ℕ) (h:N≤s) :
    (List.range s).flatMap (fun t=> if t<N then f t else []) = (List.range N).flatMap f := by
  rw [←Nat.add_sub_of_le h,List.range_add,List.flatMap_append,List.flatMap_map]
  have E : (List.range N).flatMap (fun t=> if t<N then f t else []) = (List.range N).flatMap f :=
    List.flatMap_congr (by intro t ht; simp [show t<N by simpa using ht])
  rw [E]
  have H : (List.range (s-N)).flatMap (fun t=>if N+t<N then f (N+t) else [])=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t _
    simp [Function.comp_def,show ¬N+t<N by omega]
  rw [H,List.append_nil]
lemma choose_N (x : Arr) (d : ℕ) :
    ∃ N≥d, ∀ j<d, (∃ k,x j k=true) → seen x j N := by
  classical
  let f : ℕ→ℕ := fun j=>if h:∃ k,x j k=true then Nat.find h+1 else 0
  refine ⟨max d ((Finset.range d).sup f),le_max_left _ _,?_⟩
  intro j hj hx
  have H := (Finset.le_sup (f:=f) (Finset.mem_range.mpr hj)).trans (le_max_right d _)
  have H' : Nat.find hx+1≤max d ((Finset.range d).sup f) := by simpa [f,hx] using H
  exact ⟨Nat.find hx,by omega,Nat.find_spec hx⟩
/-- A late stage in a sufficiently long matching input can only agree with
    the old stage, or have a long zero run following a common prefix. -/
lemma word_rel {x y : Arr} {z v : C} {N d s : ℕ}
    (hN : d≤N) (hs : N≤s) (past : ∀ j<d,(∃ k,x j k=true) → seen x j N)
    (hxy : ∀ j<N,∀ k<N,y j k=x j k) (hz : ∀ k<N,v k=z k) :
    Rel d (word y v s) (word x z N) := by
  have H (t : ℕ) (ht:t∈List.range s) :
      Rel d (block y v s t) (if t<N then block x z N t else []) := by
    by_cases htN : t<N
    · have hh := hits_same hz htN.le
      rw [if_pos htN]
      by_cases hzt : z t=true
      · simp only [block,hz _ htN,hzt,if_true,hh]
        by_cases htd : t<d
        · have hj : hits z t<d := (hits_le z t).trans_lt htd
          by_cases hrow : ∃ k,x (hits z t) k=true
          · have E := row_same hs (fun k hk=> hxy _ (hj.trans_le hN) k hk) (past _ hj hrow)
            exact Or.inl (by rw [E])
          · have hmiss : ¬seen x (hits z t) N := by rintro ⟨k,_,hk⟩; exact hrow ⟨k,hk⟩
            rw [row_eq_miss _ _ _ hmiss]
            rcases row_late (s:=s) (fun k hk=>hxy _ (hj.trans_le hN) k hk) hmiss with e|⟨m,hm,e⟩
            · exact Or.inl (by rw [e])
            · rw [e]
              exact PrefixGate.join (Or.inl rfl) (by simpa using PrefixGate.zeros (hN.trans hm) [] [true])
        · exact PrefixGate.zeros (by omega) _ _
      · have hv : v t=false := by rw [hz _ htN]; cases h:z t <;> simp_all
        have hzt' : z t=false := by cases h:z t <;> simp_all
        simp [block,hv,hzt',PrefixGate.Rel]
    · rw [if_neg htN]
      by_cases hv : v t=true
      · simp only [block,hv,if_true]
        exact PrefixGate.zeros (by omega) _ _
      · have hvt : v t=false := by cases h:v t <;> simp_all
        simp [block,hvt,PrefixGate.Rel]
  have F := PrefixGate.flat (block y v s) (fun t=>if t<N then block x z N t else []) (List.range s) H
  rw [flat_cut _ N s hs] at F
  exact PrefixGate.join F (Or.inl rfl)
lemma pre_succ (x : Arr) (z : C) (s : ℕ) :
    pre x z (s+1)=pre x z s ++ trueBlock x z s := by
  simp [pre,List.range_succ,List.flatMap_append]
lemma pre_append (x : Arr) (z:C) {s t : ℕ} (h:s≤t) :
    ∃ v, pre x z t=pre x z s ++ v := by
  rw [←Nat.add_sub_of_le h,pre,List.range_add,List.flatMap_append]
  exact ⟨_,rfl⟩
lemma offset_mono (x : Arr) (z:C) : Monotone (offset x z) := by
  intro s t h
  obtain ⟨v,e⟩ := pre_append x z h
  unfold offset
  rw [e,List.length_append]
  omega
lemma pre_length_hit (x : Arr) (z:C) (t : ℕ) (hz : z t=true) :
    t+1≤(pre x z (t+1)).length := by
  rw [pre_succ,trueBlock,hz]
  simp
  omega

end
end RationalSeq
