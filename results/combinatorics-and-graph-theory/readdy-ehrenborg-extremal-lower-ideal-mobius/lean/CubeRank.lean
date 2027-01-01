import MaskCount
import Biregular

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy
attribute [local instance] Classical.propDecidable

def cubeData (r n : ℕ) : RankData (Cube r n) := ⟨n+1,cubeRank,cubeRank_strict,cubeRank_bot r n,cubeRank_top r n⟩
@[simp] lemma cubeData_R (r n : ℕ) : (cubeData r n).R=n+1 := rfl
@[simp] lemma cubeData_rank (r n : ℕ) (x : Cube r n) : (cubeData r n).ρ x=cubeRank x := rfl

lemma cube_rankSet_zero (r n : ℕ) : rankSet (cubeData r n) 0={⊥} := by
  ext x; rw [mem_rankSet,mem_singleton,rank_zero_iff]

lemma cube_rank_card_bot (r n : ℕ) : (rankSet (cubeData r n) 0).card=1 := by rw [cube_rankSet_zero,card_singleton]

-- A rank i+1 consists exactly of strings with i stars, as a finite subtype.
lemma cube_rank_card (r n i : ℕ) : (rankSet (cubeData r n) (i+1)).card=n.choose i*r^(n-i) := by
  classical
  let S := rankSet (cubeData r n) (i+1)
  let F : {f : String r n // starCount f=i} → S := fun f=>⟨(f.val:Cube r n),
    (mem_rankSet (cubeData r n) (i+1) _).mpr (by simp [f.property])⟩
  have hf : Function.Bijective F := by
    constructor
    · intro a b h
      apply Subtype.ext
      have H : ((a.val:Cube r n))=(b.val:Cube r n) := congrArg Subtype.val h
      exact WithBot.coe_injective H
    · intro x
      rcases x with ⟨x,hx⟩
      have hr := (mem_rankSet (cubeData r n) (i+1) x).mp hx
      cases x with
      | none => change 0=i+1 at hr; omega
      | some x =>
        have hr' : starCount x=i := by change starCount x+1=i+1 at hr; omega
        exact ⟨⟨x,hr'⟩,Subtype.ext rfl⟩
  have H := Fintype.card_congr (Equiv.ofBijective F hf)
  rw [rank_count_mask,Fintype.card_coe] at H
  exact H.symm

lemma cube_rank_nonempty {r n : ℕ} (hr : 0<r) {i : ℕ} (hi : i≤n+1) :
    (rankSet (cubeData r n) i).Nonempty := by
  apply Finset.card_pos.mp
  cases i with
  | zero => rw [cube_rank_card_bot]; omega
  | succ i => rw [cube_rank_card]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos hr _)

-- Cardinality of a finite predicate as a filtered univ.
lemma card_pred {X : Type*} [Fintype X] (p : X→Prop) [DecidablePred p] :
    Fintype.card {x : X // p x} = (Finset.univ.filter p).card := by
  classical
  let F : {x : X // p x} ≃ ↥(Finset.univ.filter p) :=
    { toFun := fun x=>⟨x.val,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩
      invFun := fun x=>⟨x.val,(mem_filter.mp x.property).2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  rw [Fintype.card_congr F,Fintype.card_coe]

end Readdy
