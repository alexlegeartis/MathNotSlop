import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
open Finset
namespace Mykh
lemma cancel_words {ι : Type*} [DecidableEq ι] (A C : Finset ι) (h : C ⊆ A) :
    (∑ B ∈ A.powerset, if C ⊆ B then (-1:ℝ)^(A.card-B.card) else 0) =
      if C = A then 1 else 0 := by
  by_cases he : C=A
  · subst C
    rw [sum_eq_single_of_mem A (mem_powerset.mpr (Subset.refl _))]
    · simp
    intro B hb hn
    exact if_neg (fun hs => hn (Subset.antisymm (mem_powerset.mp hb) hs))
  rw [if_neg he]
  obtain ⟨i,hi,hic⟩ := not_subset.mp (show ¬ A ⊆ C from fun ha => he (Subset.antisymm h ha))
  have eq : A = insert i (A.erase i) := (insert_erase hi).symm
  conv_lhs => lhs; rw [eq]
  rw [sum_powerset_insert (notMem_erase i A),← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro B hb
  have hs := mem_powerset.mp hb
  have hn : i ∉ B := fun hiB => notMem_erase i A (hs hiB)
  have hlt : B.card < A.card := lt_of_le_of_lt (card_le_card hs) (card_erase_lt_of_mem hi)
  have hiBiff : C ⊆ insert i B ↔ C ⊆ B := by
    constructor
    · intro h j hj
      exact (mem_insert.mp (h hj)).resolve_left (by rintro rfl; contradiction)
    · exact fun h => h.trans (subset_insert _ _)
  rw [card_insert_of_notMem hn]
  by_cases hh : C ⊆ B
  · rw [if_pos hh,if_pos (hiBiff.mpr hh),show A.card - B.card = A.card - (B.card+1) + 1 by omega,pow_succ]
    simp
  · rw [if_neg hh,if_neg (fun h => hh (hiBiff.mp h)),zero_add]
end Mykh
