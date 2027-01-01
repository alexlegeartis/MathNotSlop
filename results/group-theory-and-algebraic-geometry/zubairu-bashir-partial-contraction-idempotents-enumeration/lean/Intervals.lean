import Base
namespace ZB
open Finset
noncomputable section
variable {n : ℕ} (S : Finset (Fin n)) (h : S.Nonempty)

abbrev State := ↥S
def label (x : State S) : ℕ := x.val.val
def lo : State S := ⟨S.min' h,S.min'_mem h⟩
def hi : State S := ⟨S.max' h,S.max'_mem h⟩
def leftLen : ℕ := label S (lo S h)
def rightLen : ℕ := n-1-label S (hi S h)
lemma lo_le (x : State S) : label S (lo S h) ≤ label S x := S.min'_le x.val x.property
lemma le_hi (x : State S) : label S x ≤ label S (hi S h) := S.le_max' x.val x.property
lemma lo_hi : leftLen S h ≤ label S (hi S h) := lo_le S h (hi S h)
lemma lo_lt_n : leftLen S h<n := (lo S h).val.isLt
lemma hi_lt_n : label S (hi S h)<n := (hi S h).val.isLt
lemma span_count : leftLen S h + (label S (hi S h)-leftLen S h+1) + rightLen S h = n := by
  have ha := lo_hi S h; have hb := hi_lt_n S h
  unfold rightLen; omega

abbrev LeftTail := Tail (label S) (lo S h) (leftLen S h)
abbrev RightTail := Tail (label S) (hi S h) (rightLen S h)

def leftPos : Fin (leftLen S h) ↪ Fin n where
  toFun k := ⟨leftLen S h-(k.val+1),by have H := lo_lt_n S h; omega⟩
  inj' := by intro k l he; have H := congrArg Fin.val he; change leftLen S h-(k.val+1)=leftLen S h-(l.val+1) at H; apply Fin.ext; omega

def rightPos : Fin (rightLen S h) ↪ Fin n where
  toFun k := ⟨label S (hi S h)+(k.val+1),by have H := hi_lt_n S h; have hh := k.isLt; unfold rightLen at hh; omega⟩
  inj' := by intro k l he; have H := congrArg Fin.val he; change label S (hi S h)+(k.val+1)=label S (hi S h)+(l.val+1) at H; apply Fin.ext; omega

@[simp] lemma leftPos_val (k : Fin (leftLen S h)) : (leftPos S h k).val=leftLen S h-(k.val+1) := rfl
@[simp] lemma rightPos_val (k : Fin (rightLen S h)) : (rightPos S h k).val=label S (hi S h)+(k.val+1) := rfl
lemma leftPos_lt (k : Fin (leftLen S h)) : (leftPos S h k).val<leftLen S h := by have hk := k.isLt; rw [leftPos_val]; omega
lemma rightPos_gt (k : Fin (rightLen S h)) : label S (hi S h)<(rightPos S h k).val := by simp
lemma left_cover (x : Fin n) (hx : x.val<leftLen S h) : ∃ k, leftPos S h k=x := by
  refine ⟨⟨leftLen S h-(x.val+1),by omega⟩,Fin.ext ?_⟩
  simp; omega
lemma right_cover (x : Fin n) (hx : label S (hi S h)<x.val) : ∃ k, rightPos S h k=x := by
  refine ⟨⟨x.val-(label S (hi S h)+1),by have H := x.isLt; unfold rightLen; omega⟩,Fin.ext ?_⟩
  simp; omega
lemma left_disjoint (k : Fin (leftLen S h)) : leftPos S h k ∉ S := by
  intro hk
  have H := lo_le S h ⟨leftPos S h k,hk⟩
  change leftLen S h≤(leftPos S h k).val at H
  exact (not_le_of_gt (leftPos_lt S h k)) H
lemma right_disjoint (k : Fin (rightLen S h)) : rightPos S h k ∉ S := by
  intro hk
  have H := le_hi S h ⟨rightPos S h k,hk⟩
  change (rightPos S h k).val≤label S (hi S h) at H
  exact (not_le_of_gt (rightPos_gt S h k)) H

lemma map_fixed (f : MapAt n S) (x : State S) : f.val x.val=some x.val := by
  apply (mem_fixSet f.val x.val).mp
  rw [f.property.2.2]
  exact x.property
lemma map_image (f : MapAt n S) {x y : Fin n} (hf : f.val x=some y) : y∈S := by
  have he := (idem_iff f.val).mp f.property.2.1 x y hf
  rw [← f.property.2.2,mem_fixSet]; exact he

def imageTo (f : MapAt n S) (x : Fin n) : Option (State S) :=
  match hx : f.val x with
  | none => none
  | some y => some ⟨y,map_image S f hx⟩
@[simp] lemma imageTo_map (f : MapAt n S) (x : Fin n) : (imageTo S f x).map Subtype.val=f.val x := by
  unfold imageTo; split <;> simp_all
lemma imageTo_some (f : MapAt n S) {x : Fin n} {y : State S} (hf : imageTo S f x=some y) : f.val x=some y.val := by
  rw [← imageTo_map S f x,hf]; rfl
lemma imageTo_of_some (f : MapAt n S) {x : Fin n} {y : State S} (hf : f.val x=some y.val) : imageTo S f x=some y := by
  unfold imageTo; split
  · rename_i he; rw [he] at hf; contradiction
  · rename_i z he; have hh : z=y.val := Option.some.inj (he.symm.trans hf)
    exact congrArg some (Subtype.ext hh)

lemma center_value (f : MapAt n S) (x : Fin n) (hlo : leftLen S h≤x.val) (hhi : x.val≤label S (hi S h)) :
    f.val x = if x∈S then some x else none := by
  by_cases hx : x∈S
  · simpa [hx] using map_fixed S f ⟨x,hx⟩
  · rw [if_neg hx]
    cases hf : f.val x with
    | none => rfl
    | some y =>
      have he := center_fixed f.property.1 (map_fixed S f (lo S h)) (map_fixed S f (hi S h)) hf hlo hhi
      subst y
      exact (hx (map_image S f hf)).elim

lemma left_good (f : MapAt n S) : TailGood (label S) (lo S h) (fun k : Fin (leftLen S h) => imageTo S f (leftPos S h k)) := by
  constructor
  · intro k j hj
    have H := f.property.1 (lo S h).val (leftPos S h k) (lo S h).val j.val (map_fixed S f (lo S h)) (imageTo_some S f hj)
    change Nat.dist (label S (lo S h)) (label S j)≤Nat.dist (leftLen S h) (leftLen S h-(k.val+1)) at H
    have he : Nat.dist (leftLen S h) (leftLen S h-(k.val+1))=k.val+1 := by unfold Nat.dist; omega
    rwa [he] at H
  · intro k l j t hj ht
    have H := f.property.1 (leftPos S h k) (leftPos S h l) j.val t.val (imageTo_some S f hj) (imageTo_some S f ht)
    change Nat.dist (label S j) (label S t)≤Nat.dist (leftLen S h-(k.val+1)) (leftLen S h-(l.val+1)) at H
    have he : Nat.dist (leftLen S h-(k.val+1)) (leftLen S h-(l.val+1))=Nat.dist k.val l.val := by unfold Nat.dist; omega
    rwa [he] at H
lemma right_good (f : MapAt n S) : TailGood (label S) (hi S h) (fun k : Fin (rightLen S h) => imageTo S f (rightPos S h k)) := by
  constructor
  · intro k j hj
    have H := f.property.1 (hi S h).val (rightPos S h k) (hi S h).val j.val (map_fixed S f (hi S h)) (imageTo_some S f hj)
    change Nat.dist (label S (hi S h)) (label S j)≤Nat.dist (label S (hi S h)) (label S (hi S h)+(k.val+1)) at H
    have he : Nat.dist (label S (hi S h)) (label S (hi S h)+(k.val+1))=k.val+1 := by unfold Nat.dist; omega
    rwa [he] at H
  · intro k l j t hj ht
    have H := f.property.1 (rightPos S h k) (rightPos S h l) j.val t.val (imageTo_some S f hj) (imageTo_some S f ht)
    change Nat.dist (label S j) (label S t)≤Nat.dist (label S (hi S h)+(k.val+1)) (label S (hi S h)+(l.val+1)) at H
    have he : Nat.dist (label S (hi S h)+(k.val+1)) (label S (hi S h)+(l.val+1))=Nat.dist k.val l.val := by unfold Nat.dist; omega
    rwa [he] at H

def splitMap (f : MapAt n S) : LeftTail S h × RightTail S h :=
  (⟨fun k=>imageTo S f (leftPos S h k),left_good S h f⟩,⟨fun k=>imageTo S f (rightPos S h k),right_good S h f⟩)

end
end ZB
