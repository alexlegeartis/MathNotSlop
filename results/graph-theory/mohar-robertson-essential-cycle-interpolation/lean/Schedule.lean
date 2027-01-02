import Rank
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Interp
open Finset
variable {V : Type*} [AddCommGroup V] [Module F V] {I : Type*} [DecidableEq I]
lemma row_twice (r : V →ₗ[F] F) : r+r=0 := by
  ext x
  exact CharTwo.add_self_eq_zero (r x)
lemma row_cancel (r e : V →ₗ[F] F) (h : r+e=0) : e=r := by
  exact add_left_cancel (h.trans (row_twice r).symm)
theorem schedule (w : I → V →ₗ[F] F) (P : Finset I → (V →ₗ[F] F) → Prop)
    (done : ∀ r, r≠0 → P ∅ r)
    (single : ∀ (S : Finset I) r i, i ∈ S → r≠0 → r+w i≠0 → P (S.erase i) (r+w i) → P S r)
    (pair : ∀ (S : Finset I) r i j, i ∈ S → j ∈ S → i≠j → r≠0 → w i=r → w j=r →
       P ((S.erase i).erase j) r → P S r)
    (S : Finset I) (r : V →ₗ[F] F) (hr : r≠0) (ht : r + ∑ i ∈ S,w i ≠ 0) : P S r := by
  classical
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases h : ∃ i ∈ S, r+w i≠0
    · obtain ⟨i,hi,hne⟩ := h
      apply single S r i hi hr hne
      apply ih _ (erase_ssubset hi) _ hne
      rwa [add_assoc,add_sum_erase _ _ hi]
    have same (i) (hi : i ∈ S) : w i = r :=
      row_cancel _ _ (Classical.byContradiction fun hn => h ⟨i,hi,hn⟩)
    by_cases he : S.Nonempty
    · obtain ⟨i,hi⟩ := he
      have hj : (S.erase i).Nonempty := by
        by_contra h0
        apply ht
        rw [←add_sum_erase S w hi,not_nonempty_iff_eq_empty.mp h0,sum_empty,add_zero,same i hi,row_twice]
      obtain ⟨j,hj⟩ := hj
      have hj' := mem_erase.mp hj
      apply pair S r i j hi hj'.2 hj'.1.symm hr (same i hi) (same j hj'.2)
      apply ih _ ((erase_ssubset hj).trans (erase_ssubset hi)) _ hr
      rw [←add_sum_erase S w hi,←add_sum_erase (S.erase i) w hj,
        same i hi,same j hj'.2,←add_assoc r r (∑ k ∈ (S.erase i).erase j,w k),row_twice,zero_add] at ht
      exact ht
    rw [not_nonempty_iff_eq_empty.mp he]
    exact done r hr
end Interp
