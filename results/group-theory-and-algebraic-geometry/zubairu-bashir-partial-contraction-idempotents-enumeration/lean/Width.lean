import Merge
open Finset
namespace ZB
lemma occupied_merge {n : ℕ} (S : Finset (Fin n)) (h : S.Nonempty)
    (L : LeftTail S h) (R : RightTail S h) :
    occupied (mergeVal S h L R) = S.card + occupied L.val + occupied R.val := by
  let A := (univ.filter (fun k => (L.val k).isSome)).map (leftPos S h)
  let B := (univ.filter (fun k => (R.val k).isSome)).map (rightPos S h)
  have da : Disjoint S A := by
    apply disjoint_left.mpr
    intro i hi ha
    obtain ⟨k,_,rfl⟩ := mem_map.mp ha
    exact left_disjoint S h k hi
  have db : Disjoint (S ∪ A) B := by
    apply disjoint_left.mpr
    intro i hi hb
    obtain ⟨k,_,rfl⟩ := mem_map.mp hb
    rcases mem_union.mp hi with hx|hx
    · exact right_disjoint S h k hx
    obtain ⟨j,_,he⟩ := mem_map.mp hx
    have lt := leftPos_lt S h j
    rw [he] at lt
    exact (not_lt_of_ge (lo_hi S h)) ((rightPos_gt S h k).trans lt)
  have e : univ.filter (fun x => (mergeVal S h L R x).isSome) = S ∪ A ∪ B := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, A, B, mem_map]
    constructor
    · intro hx
      cases he : mergeVal S h L R x with
      | none => simp [he] at hx
      | some y =>
        rcases merge_cases S h L R he with ⟨k,j,hk,hj,_⟩|⟨hs,_⟩|⟨k,j,hk,hj,_⟩
        · exact .inl (.inr ⟨k,by simp [hj],hk⟩)
        · exact .inl (.inl hs)
        · exact .inr ⟨k,by simp [hj],hk⟩
    · rintro ((hs|⟨k,hk,rfl⟩)|⟨k,hk,rfl⟩)
      · have hx : mergeVal S h L R x = some x := merge_fixed S h L R ⟨x,hs⟩
        simp [hx]
      · simpa using hk
      · simpa using hk
  unfold occupied
  rw [e, card_union_of_disjoint db, card_union_of_disjoint da]
  simp only [A,B,card_map]
end ZB
