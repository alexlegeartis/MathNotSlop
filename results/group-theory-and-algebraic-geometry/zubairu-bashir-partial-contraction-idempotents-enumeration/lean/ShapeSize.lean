import Shape
import Mathlib.Data.Finset.Powerset
namespace ZB
open Finset
noncomputable section

/-- All internal positions can be chosen independently; the endpoints must
be included. At span zero the endpoints coincide. -/
theorem shape_card (D : ℕ) : Fintype.card (Shape D)=2^(D-1) := by
  classical
  let B : Finset (Fin (D+1)) := {0,Fin.last D}
  let U : Finset (Fin (D+1)) := univ
  let F : Finset (Finset (Fin (D+1))) := (U.powerset).filter (fun T => B⊆T)
  have he : Fintype.card (Shape D)=F.card := by
    apply Fintype.card_of_subtype
    intro T
    simp only [F,mem_filter,mem_powerset,U,subset_univ,true_and,B]
    rw [insert_subset_iff,singleton_subset_iff]
  rw [he]
  have hF : F=((U\B).powerset).image (fun T=>T∪B) := by
    ext T
    simp only [F,mem_filter,mem_powerset,U,subset_univ,true_and,mem_image]
    constructor
    · intro h
      refine ⟨T\B,?_,sdiff_union_of_subset h⟩
      intro x hx
      simp only [mem_sdiff,mem_univ,true_and] at hx ⊢
      exact hx.2
    · rintro ⟨T',ht,rfl⟩
      exact subset_union_right
  rw [hF,card_image_of_injOn,card_powerset,card_sdiff_of_subset (show B⊆U from subset_univ B)]
  · have hc : U.card-B.card=D-1 := by
      by_cases h : D=0
      · subst D; simp [U,B]
      · have hne : (0:Fin (D+1))≠Fin.last D := by
          intro e
          have H := congrArg Fin.val e
          simp at H
          omega
        simp [U,B,hne]
    rw [hc]
  · intro a ha b hb hab
    have hda : Disjoint a B := by
      apply disjoint_left.mpr
      intro x hx hxb
      exact (mem_sdiff.mp ((mem_powerset.mp ha) hx)).2 hxb
    have hdb : Disjoint b B := by
      apply disjoint_left.mpr
      intro x hx hxb
      exact (mem_sdiff.mp ((mem_powerset.mp hb) hx)).2 hxb
    have h := congrArg (fun S : Finset (Fin (D+1)) => S\B) hab
    rwa [union_sdiff_cancel_right hda,union_sdiff_cancel_right hdb] at h

theorem shapes_total (n : ℕ) : (∑ D ∈ range (n+1), Fintype.card (Shape D))=2^n := by
  induction n with
  | zero => simp [shape_card]
  | succ n ih =>
    rw [sum_range_succ,ih,shape_card,Nat.add_sub_cancel,pow_succ]
    omega

end
end ZB
