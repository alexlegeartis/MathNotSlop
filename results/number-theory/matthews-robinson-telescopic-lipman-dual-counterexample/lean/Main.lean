import Rows

namespace MR
open Set
noncomputable section

/-- The actual counterexample, including its type and witness. -/
theorem telescopic_symmetric_counterexample :
    Numerical S ∧ Telescopic S ∧ Symmetric S ∧ Frobenius S 1383 ∧
    49∈Biter S 17 ∧ 49∉Liter S 17 :=
  ⟨S_numerical,S_telescopic,S_symmetric,S_Frobenius,B17_mem49,L17_excludes49⟩

theorem failed_inclusion : ¬ (Biter S 17≤Liter S 17) :=
  fun incl=>L17_excludes49 (incl B17_mem49)

/-- Both class questions after Eq. (1) in Matthews--Robinson have
negative answers. No assertion about 3-generated semigroups is made. -/
theorem symmetric_class_refuted :
    ¬ (∀ T:AddSubmonoid ℕ,Numerical T→Symmetric T→∀ i:ℕ,Biter T i≤Liter T i):=
  fun H=>failed_inclusion (H S S_numerical S_symmetric 17)

theorem telescopic_class_refuted :
    ¬ (∀ T:AddSubmonoid ℕ,Numerical T→Telescopic T→∀ i:ℕ,Biter T i≤Liter T i):=
  fun H=>failed_inclusion (H S S_numerical S_telescopic 17)

/-- The literal finite-complement quantifier of the 2007 definition. -/
theorem symmetric_cofinite_refuted :
    ¬ (∀ T:AddSubmonoid ℕ, Set.Finite {n:ℕ | n∉T}→
      Symmetric T→∀ i:ℕ,Biter T i≤Liter T i):=
  fun H=>failed_inclusion (H S S_finite_complement S_symmetric 17)

theorem telescopic_cofinite_refuted :
    ¬ (∀ T:AddSubmonoid ℕ, Set.Finite {n:ℕ | n∉T}→
      Telescopic T→∀ i:ℕ,Biter T i≤Liter T i):=
  fun H=>failed_inclusion (H S S_finite_complement S_telescopic 17)

/-- Printed gap sequence, in its exact integer form. -/
theorem gap_sequence :
    (List.range 18).map (fun i=>gapCount (Biter S i)) =
    [692,691,687,678,662,639,609,572,528,479,426,396,348,289,222,180,132,61] := by
  change [gapCount (Biter S 0),gapCount (Biter S 1),gapCount (Biter S 2),
    gapCount (Biter S 3),gapCount (Biter S 4),gapCount (Biter S 5),
    gapCount (Biter S 6),gapCount (Biter S 7),gapCount (Biter S 8),
    gapCount (Biter S 9),gapCount (Biter S 10),gapCount (Biter S 11),
    gapCount (Biter S 12),gapCount (Biter S 13),gapCount (Biter S 14),
    gapCount (Biter S 15),gapCount (Biter S 16),gapCount (Biter S 17)] = _
  rw [gaps_exact 0 (by decide),gaps_exact 1 (by decide),
    gaps_exact 2 (by decide),gaps_exact 3 (by decide),gaps_exact 4 (by decide),
    gaps_exact 5 (by decide),gaps_exact 6 (by decide),gaps_exact 7 (by decide),
    gaps_exact 8 (by decide),gaps_exact 9 (by decide),gaps_exact 10 (by decide),
    gaps_exact 11 (by decide),gaps_exact 12 (by decide),gaps_exact 13 (by decide),
    gaps_exact 14 (by decide),gaps_exact 15 (by decide),gaps_exact 16 (by decide),
    gaps_exact 17 (by decide)]
  rfl

#print axioms telescopic_symmetric_counterexample
#print axioms failed_inclusion
#print axioms symmetric_class_refuted
#print axioms telescopic_class_refuted
#print axioms symmetric_cofinite_refuted
#print axioms telescopic_cofinite_refuted
#print axioms Biter_finite_complement
#print axioms gap_sequence
#print axioms gaps_exact
#print axioms iter_repr
#print axioms S_reflection_equiv
#print axioms S_telescopic
#print axioms L_formula
#print axioms dual_gen_iff
#print axioms Biter_numerical
#print axioms checkRow_sound
#print axioms checked_transition
end
end MR
