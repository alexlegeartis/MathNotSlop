import TailFirst
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ZB
open Finset
noncomputable section
variable {ι R : Type*} [Fintype ι] [CommSemiring R]

lemma sum_allowed (p : ι→Prop) (g : ι→R) [DecidablePred p] :
    ∑ j : Subtype p, g j.val = ∑ j : ι, if p j then g j else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype (univ.filter p) (by simp) g

lemma tail_recurrence (z : ι→ℕ) (i : ι) (m : ℕ) (v:R) :
    tailPoly z i m v = 1+v*(∑ a : Fin m, ∑ j : ι,
      if Nat.dist (z i) (z j)≤a.val+1 then tailPoly z j (m-(a.val+1)) v else 0) := by
  classical
  let e := firstEquiv z i m
  have he : tailPoly z i m v = ∑ t : FirstChoice z i m, v ^ occupied (firstJoin z i m t).val := by
    unfold tailPoly
    exact (e.sum_comp (fun t : Tail z i m => v ^ occupied t.val)).symm
  rw [he,Fintype.sum_sum_type,Fintype.sum_sigma]
  have h (a : Fin m) : (∑ c : (Σ j : {j:ι // Nat.dist (z i) (z j)≤a.val+1}, Tail z j.1 (m-(a.val+1))),
      v ^ occupied (firstJoin z i m (Sum.inr ⟨a,c⟩)).val) = v*(∑ j : ι, if Nat.dist (z i) (z j)≤a.val+1 then tailPoly z j (m-(a.val+1)) v else 0) := by
    rw [Fintype.sum_sigma]
    simp_rw [firstJoin,occupied_join,pow_add,pow_one,← Finset.mul_sum]
    rw [← sum_allowed]
    rfl
  simp only [firstJoin,occupied_empty,pow_zero,Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_nsmul]
  -- The remaining sum is exactly the first-choice contribution.
  have he' : (∑ a : Fin m, ∑ c : (Σ j : {j:ι // Nat.dist (z i) (z j)≤a.val+1}, Tail z j.1 (m-(a.val+1))),
      v ^ occupied (joinTail a c.1.val c.2.val)) = v*(∑ a : Fin m, ∑ j : ι, if Nat.dist (z i) (z j)≤a.val+1 then tailPoly z j (m-(a.val+1)) v else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    exact h a
  rw [he']

@[simp] lemma tail_zero (z : ι→ℕ) (i : ι) (v:R) : tailPoly z i 0 v=1 := by rw [tail_recurrence]; simp

end
end ZB
