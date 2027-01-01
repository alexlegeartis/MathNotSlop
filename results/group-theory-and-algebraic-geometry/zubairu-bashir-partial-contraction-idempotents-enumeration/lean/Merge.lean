import Intervals
namespace ZB
open Finset
noncomputable section
variable {n : ℕ} (S : Finset (Fin n)) (h : S.Nonempty)
variable (L : LeftTail S h) (R : RightTail S h)

def mergeVal : PMap n := fun x =>
  if hl : x.val<leftLen S h then (L.val ⟨leftLen S h-(x.val+1),by omega⟩).map Subtype.val
  else if hr : label S (hi S h)<x.val then (R.val ⟨x.val-(label S (hi S h)+1),by
    have H := x.isLt; unfold rightLen; omega⟩).map Subtype.val
  else if x∈S then some x else none

@[simp] lemma merge_left (k : Fin (leftLen S h)) : mergeVal S h L R (leftPos S h k)=(L.val k).map Subtype.val := by
  unfold mergeVal
  rw [dif_pos (leftPos_lt S h k)]
  apply congrArg (fun q => (L.val q).map Subtype.val)
  apply Fin.ext
  simp; omega
@[simp] lemma merge_right (k : Fin (rightLen S h)) : mergeVal S h L R (rightPos S h k)=(R.val k).map Subtype.val := by
  have hnl : ¬ (rightPos S h k).val<leftLen S h := by have H := lo_hi S h; have H' := rightPos_gt S h k; omega
  unfold mergeVal
  rw [dif_neg hnl,dif_pos (rightPos_gt S h k)]
  apply congrArg (fun q => (R.val q).map Subtype.val)
  apply Fin.ext
  simp; omega
lemma merge_center (x : Fin n) (hl : leftLen S h≤x.val) (hr : x.val≤label S (hi S h)) :
    mergeVal S h L R x = if x∈S then some x else none := by
  simp [mergeVal,not_lt_of_ge hl,not_lt_of_ge hr]
lemma merge_fixed (x : State S) : mergeVal S h L R x.val=some x.val := by
  have h1 := lo_le S h x; have h2 := le_hi S h x
  rw [merge_center S h L R x.val h1 h2,if_pos x.property]

lemma merge_cases {x y : Fin n} (he : mergeVal S h L R x=some y) :
    (∃ k : Fin (leftLen S h), ∃ j : State S, leftPos S h k=x ∧ L.val k=some j ∧ j.val=y) ∨
    (x∈S ∧ y=x) ∨
    (∃ k : Fin (rightLen S h), ∃ j : State S, rightPos S h k=x ∧ R.val k=some j ∧ j.val=y) := by
  by_cases hl : x.val<leftLen S h
  · obtain ⟨k,hk⟩ := left_cover S h x hl
    rw [← hk,merge_left] at he
    cases hj : L.val k with
    | none => simp [hj] at he
    | some j =>
      have hy : j.val=y := by simpa [hj] using he
      exact Or.inl ⟨k,j,hk,hj,hy⟩
  · by_cases hr : label S (hi S h)<x.val
    · obtain ⟨k,hk⟩ := right_cover S h x hr
      rw [← hk,merge_right] at he
      cases hj : R.val k with
      | none => simp [hj] at he
      | some j =>
        have hy : j.val=y := by simpa [hj] using he
        exact Or.inr (Or.inr ⟨k,j,hk,hj,hy⟩)
    · rw [merge_center S h L R x (by omega) (by omega)] at he
      by_cases hx : x∈S
      · rw [if_pos hx,Option.some.injEq] at he; exact Or.inr (Or.inl ⟨hx,he.symm⟩)
      · rw [if_neg hx] at he; contradiction

lemma merge_images {x y : Fin n} (he : mergeVal S h L R x=some y) : y∈S := by
  rcases merge_cases S h L R he with ⟨k,j,hk,hj,rfl⟩|⟨hx,rfl⟩|⟨k,j,hk,hj,rfl⟩
  · exact j.property
  · exact hx
  · exact j.property
lemma merge_idem : Idem (mergeVal S h L R) := (idem_iff _).mpr fun x y he =>
  merge_fixed S h L R ⟨y,merge_images S h L R he⟩
lemma merge_fixSet : fixSet (mergeVal S h L R)=S := by
  ext x
  exact ⟨fun hx => merge_images S h L R ((mem_fixSet _ _).mp hx),fun hx => (mem_fixSet _ _).mpr (merge_fixed S h L R ⟨x,hx⟩)⟩

-- All cross-region inequalities follow from the anchored inequalities and
-- the triangle inequality. Here inputs are ordered to avoid repetition.
lemma merge_ordered {x y p q : Fin n} (hxy : x.val≤y.val)
    (hx : mergeVal S h L R x=some p) (hy : mergeVal S h L R y=some q) :
    Nat.dist p.val q.val≤Nat.dist x.val y.val := by
  have hab := lo_hi S h
  rcases merge_cases S h L R hx with ⟨k,j,hk,hj,hp⟩|⟨hxs,hp⟩|⟨k,j,hk,hj,hp⟩ <;>
    rcases merge_cases S h L R hy with ⟨l,t,hl,ht,hq⟩|⟨hys,hq⟩|⟨l,t,hl,ht,hq⟩
  · subst x; subst p; subst y; subst q
    have H := L.property.2 k l j t hj ht
    change Nat.dist j.val.val t.val.val≤Nat.dist k.val l.val at H
    simp only [leftPos_val]
    unfold Nat.dist at H ⊢; omega
  · subst x; subst p; subst q
    have H := L.property.1 k j hj
    have h1 : leftLen S h≤y.val := lo_le S h ⟨y,hys⟩
    have h2 := Nat.dist.triangle_inequality j.val.val (leftLen S h) y.val
    change Nat.dist (leftLen S h) j.val.val≤k.val+1 at H
    simp only [leftPos_val]
    unfold Nat.dist at H h2 ⊢; omega
  · subst x; subst p; subst y; subst q
    have H := L.property.1 k j hj
    have H' := R.property.1 l t ht
    have h1 := Nat.dist.triangle_inequality j.val.val (leftLen S h) t.val.val
    have h2 := Nat.dist.triangle_inequality (leftLen S h) (label S (hi S h)) t.val.val
    change Nat.dist (leftLen S h) j.val.val≤k.val+1 at H
    change Nat.dist (label S (hi S h)) t.val.val≤l.val+1 at H'
    simp only [leftPos_val,rightPos_val]
    unfold Nat.dist at H H' h1 h2 ⊢; omega
  · subst y; subst p; subst q
    have H : leftLen S h≤x.val := lo_le S h ⟨x,hxs⟩
    have hh := leftPos_lt S h l; omega
  · subst p; subst q; exact le_rfl
  · subst y; subst p; subst q
    have H := R.property.1 l t ht
    have h1 : x.val≤label S (hi S h) := le_hi S h ⟨x,hxs⟩
    have h2 := Nat.dist.triangle_inequality x.val (label S (hi S h)) t.val.val
    change Nat.dist (label S (hi S h)) t.val.val≤l.val+1 at H
    simp only [rightPos_val]
    unfold Nat.dist at H h2 ⊢; omega
  · subst x; subst y
    have h1 := rightPos_gt S h k; have h2 := leftPos_lt S h l; omega
  · subst x; subst q
    have H : y.val≤label S (hi S h) := le_hi S h ⟨y,hys⟩
    have hh := rightPos_gt S h k; omega
  · subst x; subst p; subst y; subst q
    have H := R.property.2 k l j t hj ht
    change Nat.dist j.val.val t.val.val≤Nat.dist k.val l.val at H
    simp only [rightPos_val]
    unfold Nat.dist at H ⊢; omega

lemma merge_contract : Contract (mergeVal S h L R) := by
  intro x y p q hx hy
  by_cases hh : x.val≤y.val
  · exact merge_ordered S h L R hh hx hy
  · rw [Nat.dist_comm p.val q.val,Nat.dist_comm x.val y.val]
    exact merge_ordered S h L R (by omega) hy hx

def mergeMap : MapAt n S := ⟨mergeVal S h L R,merge_contract S h L R,merge_idem S h L R,merge_fixSet S h L R⟩

lemma merge_split (f : MapAt n S) : mergeMap S h (splitMap S h f).1 (splitMap S h f).2=f := by
  apply Subtype.ext
  funext x
  change mergeVal S h (splitMap S h f).1 (splitMap S h f).2 x=f.val x
  by_cases hl : x.val<leftLen S h
  · obtain ⟨k,rfl⟩ := left_cover S h x hl
    rw [merge_left]
    exact imageTo_map S f _
  · by_cases hr : label S (hi S h)<x.val
    · obtain ⟨k,rfl⟩ := right_cover S h x hr
      rw [merge_right]
      exact imageTo_map S f _
    · rw [merge_center S h _ _ x (by omega) (by omega),center_value S h f x (by omega) (by omega)]

lemma split_merge : splitMap S h (mergeMap S h L R)=(L,R) := by
  apply Prod.ext
  · apply Subtype.ext; funext k
    change imageTo S (mergeMap S h L R) (leftPos S h k)=L.val k
    have H := imageTo_map S (mergeMap S h L R) (leftPos S h k)
    change (imageTo S (mergeMap S h L R) (leftPos S h k)).map Subtype.val = mergeVal S h L R (leftPos S h k) at H
    rw [merge_left] at H
    exact Option.map_injective Subtype.val_injective H
  · apply Subtype.ext; funext k
    change imageTo S (mergeMap S h L R) (rightPos S h k)=R.val k
    have H := imageTo_map S (mergeMap S h L R) (rightPos S h k)
    change (imageTo S (mergeMap S h L R) (rightPos S h k)).map Subtype.val = mergeVal S h L R (rightPos S h k) at H
    rw [merge_right] at H
    exact Option.map_injective Subtype.val_injective H

def splitEquiv : MapAt n S ≃ LeftTail S h × RightTail S h where
  toFun := splitMap S h
  invFun := fun p => mergeMap S h p.1 p.2
  left_inv := merge_split S h
  right_inv := fun ⟨a,b⟩ => split_merge S h a b

end
end ZB
