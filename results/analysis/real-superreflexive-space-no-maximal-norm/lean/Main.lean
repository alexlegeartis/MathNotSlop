import ScopeCompanions

open MaximalNorm

#check real_HI_no_maximal
#check ferenczi_rosendal_problem_8_12
#check quaternion_group_dichotomy
#check quotientVal_lipschitz
#check canonical_kernel_split
#check compact_not_maximal
#check real_AP_implies_complex_AP

#print axioms finRank_strictlySingular
#print axioms quaternion_quadratic
#print axioms circle_power_separation
#print axioms two_root_bound
#print axioms quaternion_root_bound
#print axioms SpectralDecomposition.two_roots
#print axioms algPoly_factor
#print axioms real_poly_SS
#print axioms complex_poly_SS
#print axioms quotient_off_root
#print axioms quotient_spectrum_two_roots
#print axioms actual_spectrum_finite
#print axioms realVal_unit
#print axioms quotientVal_lipschitz
#print axioms actual_complex_decomposition
#print axioms kernel_finite_rank
#print axioms spectral_projector_range_scalar
#print axioms spectral_projector_finite
#print axioms quotient_separable
#print axioms complex_image_separable
#print axioms isometry_norm_separable
#print axioms norm_strong_topology_both_continuous
#print axioms kernelN_strong_closed
#print axioms canonical_kernel_split
#print axioms kernel_H_invariant
#print axioms kernel_F_invariant
#print axioms quaternion_group_dichotomy
#print axioms quaternion_compact_criterion
#print axioms isometry_cyclic_compact
#print axioms restriction_range_closed
#print axioms compact_from_restriction
#print axioms complexJ_involution
#print axioms complexJ_commutes
#print axioms rotation_norm_preserved
#print axioms complex_commutant_contained_compact
#print axioms abelian_subgroup_compact
#print axioms displacement_finRank
#print axioms reference_group_compact
#print axioms compact_not_maximal
#print axioms compact_not_almost_transitive
#print axioms all_equiv_groups_compact
#print axioms real_HI_no_maximal
#print axioms no_equivalent_maximal_or_AT
#print axioms real_AP_implies_complex_AP
#print axioms FRWitness.noBasisReal
#print axioms ferenczi_rosendal_problem_8_12


universe u

namespace MaximalNorm

/-- Literal general hypotheses of the note, separating the standard HI-to-no-
unconditional-basic-sequence implication from the original question's assumptions. -/
theorem literal_general_theorem {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (laws : StandardLaws.{u}) (hRenorm : RenormLaw V)
    (hClassic : HI V → NoUnconditional (𝕜:=ℝ) (V:=V))
    (hsep : TopologicalSpace.SeparableSpace V) (href : Reflexive V)
    (hhi : HI V) (hno : NoBasis V) (hinf : ¬FiniteDimensional ℝ V) :
    ∀ p : EqNorm V, IsCompact (Isometries p) ∧
      (∃ r : EqNorm V, Isometries p ⊂ Isometries r) ∧ ¬IsAlmostTransitive p :=
  real_HI_no_maximal laws hRenorm ⟨hsep,href,hhi,hno,hinf,hClassic hhi⟩

/-- No separate Hausdorff hypothesis: the injective continuous homomorphism
into the unit quaternions already implies that the source is Hausdorff. -/
theorem literal_quaternion_dichotomy {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] (f : L →* UQuat) (hf : Function.Injective f)
    (hfc : Continuous f) (hg : TorusGeometry) (ht : TorsionGeometry)
    (hcyc : cyclic_compact L) :
    IsCompact (Set.univ : Set L) ∨ ∃ A : Subgroup L, IsClosed (A : Set L) ∧
      (∀ a∈A,∀ b∈A,a*b=b*a) ∧ Finite (L ⧸ A) ∧ A.index ≤ 2 := by
  letI : T2Space L := T2Space.of_injective_continuous hf hfc
  exact quaternion_group_dichotomy f hf hfc hg ht hcyc

end MaximalNorm

#check MaximalNorm.literal_general_theorem
#check MaximalNorm.literal_quaternion_dichotomy
#print axioms MaximalNorm.literal_general_theorem
#print axioms MaximalNorm.literal_quaternion_dichotomy

