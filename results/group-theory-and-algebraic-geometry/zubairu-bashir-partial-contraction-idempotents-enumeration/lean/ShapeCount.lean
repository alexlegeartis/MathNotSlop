import Shape
import Relabel
namespace ZB
open Finset
noncomputable section

lemma shape_nonempty {D : ℕ} (T : Shape D) : T.val.Nonempty := ⟨0,T.property.1⟩
lemma shape_min {D : ℕ} (T : Shape D) : T.val.min' (shape_nonempty T)=0 :=
  (Finset.min'_eq_iff _ _ _).mpr ⟨T.property.1,fun t _ => Fin.zero_le t⟩
lemma shape_max {D : ℕ} (T : Shape D) : T.val.max' (shape_nonempty T)=Fin.last D :=
  (Finset.max'_eq_iff _ _ _).mpr ⟨T.property.2,fun t _ => Fin.le_last t⟩

variable {n : ℕ}
def statePlace (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) : State T.val ≃ State (place D l T).val :=
  Equiv.ofBijective (fun t => ⟨shiftEmb D l t.val,mem_map.mpr ⟨t.val,t.property,rfl⟩⟩) (by
    constructor
    · intro a b he
      apply Subtype.ext
      exact (shiftEmb D l).injective (congrArg Subtype.val he)
    · intro t
      obtain ⟨x,hx,he⟩ := mem_map.mp t.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩)

lemma statePlace_dist (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) (x y : State T.val) :
    Nat.dist (label T.val x) (label T.val y) = Nat.dist (label (place D l T).val (statePlace D l T x)) (label (place D l T).val (statePlace D l T y)) := by
  change Nat.dist x.val.val y.val.val = Nat.dist (l.val+x.val.val) (l.val+y.val.val)
  exact (Nat.dist_add_add_left _ _ _).symm
lemma statePlace_lo (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) :
    statePlace D l T (lo T.val (shape_nonempty T))=lo (place D l T).val (place D l T).property := by
  apply Subtype.ext
  change shiftEmb D l (T.val.min' (shape_nonempty T))=(place D l T).val.min' (place D l T).property
  rw [shape_min,place_min]
lemma statePlace_hi (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) :
    statePlace D l T (hi T.val (shape_nonempty T))=hi (place D l T).val (place D l T).property := by
  apply Subtype.ext
  change shiftEmb D l (T.val.max' (shape_nonempty T))=(place D l T).val.max' (place D l T).property
  rw [shape_max,place_max]

variable {R : Type*} [CommSemiring R]
def shapeTerm {D : ℕ} (T : Shape D) (l m : ℕ) (u v:R) : R :=
  (u*v)^T.val.card * (tailPoly (label T.val) (lo T.val (shape_nonempty T)) l v * tailPoly (label T.val) (hi T.val (shape_nonempty T)) m v)

lemma fixedTerm_place (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) (u v:R) :
    fixedTerm (place D l T).val u v=shapeTerm T l.val (n-1-D.val-l.val) u v := by
  rw [fixedTerm,dif_pos (place D l T).property,place_card,place_leftLen,place_rightLen]
  have he1 := tail_relabel (label T.val) (label (place D l T).val) (statePlace D l T) (statePlace_dist D l T) (lo T.val (shape_nonempty T)) l.val v
  have he2 := tail_relabel (label T.val) (label (place D l T).val) (statePlace D l T) (statePlace_dist D l T) (hi T.val (shape_nonempty T)) (n-1-D.val-l.val) v
  rw [statePlace_lo] at he1
  rw [statePlace_hi] at he2
  rw [← he1,← he2]
  rfl

/-- Exact normalized-shape coefficient formula. D indexes span, l translation,
and T is precisely the set of occupied fixed locations between 0 and D. -/
theorem count_shapes (n : ℕ) (u v:R) : countPoly n u v = 1+∑ D : Fin n, ∑ l : Fin (n-D.val), ∑ T : Shape D.val, shapeTerm T l.val (n-1-D.val-l.val) u v := by
  classical
  rw [count_fixed_sets,← (nzEquiv n).sum_comp,Fintype.sum_option]
  change fixedTerm (∅ : Finset (Fin n)) u v + (∑ S : NZSet n, fixedTerm S.val u v) = _
  rw [show fixedTerm (∅ : Finset (Fin n)) u v=1 by simp [fixedTerm],← (placeEquiv n).sum_comp]
  change 1 + (∑ p : ShapeChoice n, fixedTerm (placeChoice n p).val u v)=_
  simp_rw [Fintype.sum_sigma,placeChoice,fixedTerm_place]

end
end ZB
