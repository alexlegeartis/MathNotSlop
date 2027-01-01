import Coords
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
open Finset
namespace Mykh
noncomputable section
variable {ι : Type*}
def mobius (f : E ι → ℝ) (A : Finset ι) (a : E ι) :=
  ∑ B ∈ A.powerset, (-1:ℝ)^(A.card-B.card)*f (trunc B a)
lemma invert_aux (S : Finset ι) (F : Finset ι → ℝ) :
    (∑ A ∈ S.powerset, ∑ B ∈ A.powerset, (-1:ℝ)^(A.card-B.card)*F B) = F S := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi,←sum_add_distrib]
    refine Eq.trans ?_ (ih (fun B => F (insert i B)))
    apply sum_congr rfl
    intro A hA
    have hn : i ∉ A := fun h => hi (mem_powerset.mp hA h)
    rw [sum_powerset_insert hn,←add_assoc,←sum_add_distrib]
    have hzero : (∑ B ∈ A.powerset, ((-1:ℝ)^(A.card-B.card)*F B +
        (-1:ℝ)^((insert i A).card-B.card)*F B)) = 0 := by
      apply sum_eq_zero
      intro B hB
      have h := card_le_card (mem_powerset.mp hB)
      rw [card_insert_of_notMem hn,show A.card+1-B.card = A.card-B.card+1 by omega,pow_succ]
      ring
    rw [hzero,zero_add]
    apply sum_congr rfl
    intro B hB
    have hb : i ∉ B := fun h => hn (mem_powerset.mp hB h)
    rw [card_insert_of_notMem hn,card_insert_of_notMem hb]
    simp
lemma mobius_sum (f : E ι → ℝ) (a : E ι) :
    (∑ A ∈ (support a).powerset, mobius f A a) = f a := by
  simpa only [mobius,trunc_eq (support a) a (Subset.refl _)] using
    invert_aux (support a) (fun B => f (trunc B a))
end
end Mykh
