import PositiveTransfer

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem finite_markov_from_moment (U : Finset ℕ) (g : ℕ → ℕ) (j : ℕ) :
    ((U.filter fun y => g y = j+1).card : ℝ) ≤
      (∑ y ∈ U, (g y : ℝ)^2) / ((j : ℝ)+1)^2 := by
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = ∑ y ∈ U.filter (fun y => g y=j+1), ((j:ℝ)+1)^2 := by
      simp [nsmul_eq_mul]
    _ = ∑ y ∈ U.filter (fun y => g y=j+1), (g y:ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro y hy
      exact congrArg (fun a : ℝ => a^2) (by exact_mod_cast (Finset.mem_filter.mp hy).2.symm)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
      intro i _ _
      positivity)

theorem conditional_offset_sieve (U : Finset ℕ) (g : ℕ → ℕ → ℕ) (D H : ℕ)
    (J : Finset ℕ) (hJ : J ⊆ Finset.range H) (hHD : H≤D)
    (early : ℝ)
    (hEarly : ((U.filter fun y => ∃ j∈Finset.range H, ¬ (g y j=j+1 ↔ j∈J)).card : ℝ) ≤ early) :
    (U.card : ℝ) - early -
      (∑ j ∈ Finset.Ico H D, (∑ y ∈ U, (g y j : ℝ)^2) / ((j : ℝ)+1)^2) ≤
      ((U.filter fun y => ((Finset.range D).filter fun j=> g y j=j+1).card=J.card).card : ℝ) := by
  let L := Finset.Ico H D
  let E := U.filter fun y => ∃ j∈Finset.range H, ¬ (g y j=j+1 ↔ j∈J)
  let B (j : ℕ) := U.filter fun y => g y j=j+1
  let Z := L.biUnion B
  have hEZ : E ∪ Z ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (Finset.mem_filter.mp hx).1
    · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hj).1
  have he : (E.card : ℝ) ≤ early := hEarly
  have hz : (Z.card : ℝ) ≤ ∑ j ∈ L, (∑ y ∈ U, (g y j : ℝ)^2) / ((j : ℝ)+1)^2 := by
    calc
      _ ≤ ∑ j ∈ L, ((B j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun j _ => finite_markov_from_moment U (fun y=>g y j) j)
  have hc : ((E ∪ Z).card : ℝ) ≤ (E.card : ℝ)+(Z.card : ℝ) := by
    exact_mod_cast Finset.card_union_le E Z
  have hd : ((U \ (E ∪ Z)).card : ℝ) + ((E ∪ Z).card : ℝ) = U.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hEZ
  have hsub : U \ (E ∪ Z) ⊆ U.filter (fun y => ((Finset.range D).filter fun j=>g y j=j+1).card=J.card) := by
    intro y hy
    obtain ⟨hy,hnot⟩ := Finset.mem_sdiff.mp hy
    have hne : y∉E := fun h=>hnot (Finset.mem_union_left _ h)
    have hnz : y∉Z := fun h=>hnot (Finset.mem_union_right _ h)
    have hEarly' (j : ℕ) (hj : j<H) : (g y j=j+1 ↔ j∈J) := by
      by_contra h
      exact hne (Finset.mem_filter.mpr ⟨hy,j,Finset.mem_range.mpr hj,h⟩)
    have hLate (j : ℕ) (hj : H≤j) (hD : j<D) : g y j≠j+1 := by
      intro h
      exact hnz (Finset.mem_biUnion.mpr ⟨j,Finset.mem_Ico.mpr ⟨hj,hD⟩,Finset.mem_filter.mpr ⟨hy,h⟩⟩)
    apply Finset.mem_filter.mpr
    refine ⟨hy,congrArg Finset.card ?_⟩
    ext j
    rw [Finset.mem_filter,Finset.mem_range]
    constructor
    · intro ⟨hj,hp⟩
      have hh : j<H := by
        by_contra! h
        exact hLate j h hj hp
      exact (hEarly' j hh).mp hp
    · intro hj
      have hh : j<H := Finset.mem_range.mp (hJ hj)
      exact ⟨lt_of_lt_of_le hh hHD,(hEarly' j hh).mpr hj⟩
  have hfin : ((U \ (E ∪ Z)).card : ℝ) ≤ ((U.filter fun y => ((Finset.range D).filter fun j => g y j=j+1).card=J.card).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  change _ ≤ ((U.filter fun y => ((Finset.range D).filter fun j => g y j=j+1).card=J.card).card : ℝ) at hfin
  linarith

#print axioms conditional_offset_sieve
end ErdosMultiplicity
