import LocalDetails

open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace

namespace Beckhoff
noncomputable section

/-- Beckhoff (1995), p. 205, question after Theorem 25: the actual complete,
separable, unital commutative square-zero L1 Banach algebra refutes both
first countability and second countability of both actual ideal topologies.
Only the standard weak sequential compactness of the Hilbert ball is
retained as an explicit named external premise. -/
theorem beckhoff_square_zero (hw : WeakSubseq Hilbert) :
    CompleteSpace (A Hilbert) ∧ SeparableSpace (A Hilbert) ∧
    (∀ a b : A Hilbert, a*b=b*a) ∧
    ¬ @FirstCountableTopology (Id (A Hilbert)) (tauInf (A Hilbert)) ∧
    ¬ @FirstCountableTopology (Id (A Hilbert)) (tauC (A Hilbert)) ∧
    ¬ @SecondCountableTopology (Id (A Hilbert)) (tauInf (A Hilbert)) ∧
    ¬ @SecondCountableTopology (Id (A Hilbert)) (tauC (A Hilbert)) :=
  ⟨inferInstance,inferInstance,A_comm,square_zero_counterexample hw⟩

/-- Both topology traces at zero, even restricted to zero and the line
ideals, fail countable generation of the local neighborhood filter. -/
theorem beckhoff_local (hw : WeakSubseq Hilbert) :
    ¬ (@nhds _ (tauInf (A Hilbert)) (zeroId (A Hilbert))).IsCountablyGenerated ∧
    ¬ (@nhds _ (tauC (A Hilbert)) (zeroId (A Hilbert))).IsCountablyGenerated ∧
    ¬ (@nhdsWithin _ (tauInf (A Hilbert)) (zeroId (A Hilbert)) (Lines (idQ Hilbert))).IsCountablyGenerated ∧
    ¬ (@nhdsWithin _ (tauC (A Hilbert)) (zeroId (A Hilbert)) (Lines (idQ Hilbert))).IsCountablyGenerated := by
  rw [← base_idQ (H:=Hilbert)]
  exact ⟨no_countable_at_Inf (idQ Hilbert) Hilbert_infinite hw,
    no_countable_at_C (idQ Hilbert) Hilbert_infinite hw,
    no_countable_Inf (idQ Hilbert) Hilbert_infinite hw,
    no_countable_C (idQ Hilbert) Hilbert_infinite hw⟩

/-- Exact compact phase-invariant local exclusion characterization for each
of the two topologies. All phase scalars appearing here automatically have
modulus one, since the two vectors are on the unit sphere. -/
theorem beckhoff_trace (hw : WeakSubseq Hilbert) (E : Set (Sphere Hilbert)) :
    (IsCompact E ∧
      ∀ v w : Sphere Hilbert, v∈E → (∃ c : ℂ, w.val=c • v.val) → w∈E) ↔
    (∃ U : Set (Id (A Hilbert)),
      @IsOpen _ (tauInf (A Hilbert)) U ∧ zeroId (A Hilbert)∈U ∧
      Excluded (idQ Hilbert) U=E) := by
  constructor
  · rintro ⟨hE,hphase⟩
    obtain ⟨U,hC,hI,hbase,hEq⟩ := excluded_converse E hE hphase
    exact ⟨U,hI,base_idQ (H:=Hilbert) ▸ hbase,hEq⟩
  · rintro ⟨U,hU,hbase,hEq⟩
    rw [← hEq]
    exact ⟨excluded_compact (idQ Hilbert) hw hU (base_idQ (H:=Hilbert) ▸ hbase),
      excluded_phase (idQ Hilbert) U⟩

theorem beckhoff_trace_C (hw : WeakSubseq Hilbert) (E : Set (Sphere Hilbert)) :
    (IsCompact E ∧
      ∀ v w : Sphere Hilbert, v∈E → (∃ c : ℂ, w.val=c • v.val) → w∈E) ↔
    (∃ U : Set (Id (A Hilbert)),
      @IsOpen _ (tauC (A Hilbert)) U ∧ zeroId (A Hilbert)∈U ∧
      Excluded (idQ Hilbert) U=E) := by
  constructor
  · rintro ⟨hE,hphase⟩
    obtain ⟨U,hC,hI,hbase,hEq⟩ := excluded_converse E hE hphase
    exact ⟨U,hC,base_idQ (H:=Hilbert) ▸ hbase,hEq⟩
  · rintro ⟨U,hU,hbase,hEq⟩
    exact (beckhoff_trace hw E).mpr ⟨U,tauC_openInf _ hU,hbase,hEq⟩

/- Full strengthened statement in the pinned note: a genuine separable
uniform algebra, i.e. a closed, unital, point-separating complex subalgebra
of C(K,ℂ) for a compact metrizable K, neither topology first or second
countable. The exact fixed-coordinate polynomial closure is checked, not
assumed. The two retained premises are standard prior theorems only. -/
set_option maxHeartbeats 1000000 in
theorem beckhoff_uniform_algebra (hw : WeakSubseq Hilbert) (hc : CauchyCoeff) :
    CompactSpace (K Hilbert) ∧ MetrizableSpace (K Hilbert) ∧
    IsClosed (UniformAlg Hilbert : Set C(K Hilbert,ℂ)) ∧
    CompleteSpace (UniformAlg Hilbert) ∧ SeparableSpace (UniformAlg Hilbert) ∧
    UniformAlg Hilbert=BasisClosure ∧
    (∀ x y : K Hilbert, x≠y → ∃ f : UniformAlg Hilbert, f.val x≠f.val y) ∧
    (∀ a : UniformAlg Hilbert, a≠0 → ∃ x : K Hilbert, evaluation x a≠0) ∧
    ¬ @FirstCountableTopology (Id (UniformAlg Hilbert)) (tauInf (UniformAlg Hilbert)) ∧
    ¬ @FirstCountableTopology (Id (UniformAlg Hilbert)) (tauC (UniformAlg Hilbert)) ∧
    ¬ @SecondCountableTopology (Id (UniformAlg Hilbert)) (tauInf (UniformAlg Hilbert)) ∧
    ¬ @SecondCountableTopology (Id (UniformAlg Hilbert)) (tauC (UniformAlg Hilbert)) :=
  ⟨inferInstance,inferInstance,uniform_closed hc,uniform_complete hc,uniform_separable hc,
    uniform_eq_basisClosure hc,uniform_separates,evaluation_detects,uniform_counterexample hw hc⟩

end
end Beckhoff

#print axioms Beckhoff.A_norm
#print axioms Beckhoff.A_comm
#print axioms Beckhoff.kerS_surjective
#print axioms Beckhoff.tauInf_intersection
#print axioms Beckhoff.tauK_decreasing
#print axioms Beckhoff.tauC_openInf
#print axioms Beckhoff.oblique_kernels_converge
#print axioms Beckhoff.excluded_compact
#print axioms Beckhoff.excluded_converse
#print axioms Beckhoff.sphere_not_compact_cover
#print axioms Beckhoff.no_countable_local_base
#print axioms Beckhoff.Hilbert_infinite
#print axioms Beckhoff.Hilbert_span_dense
#print axioms Beckhoff.square_zero_counterexample
#print axioms Beckhoff.ball_compact
#print axioms Beckhoff.restriction_inj
#print axioms Beckhoff.jet_prop
#print axioms Beckhoff.jet_bound
#print axioms Beckhoff.uniform_closed
#print axioms Beckhoff.jet_onto
#print axioms Beckhoff.uniform_eq_basisClosure
#print axioms Beckhoff.uniform_separable
#print axioms Beckhoff.uniform_counterexample
#print axioms Beckhoff.affine_rightInverse
#print axioms Beckhoff.evaluation_onto
#print axioms Beckhoff.evaluation_cont
#print axioms Beckhoff.evaluation_detects
#print axioms Beckhoff.quotient_trace_converse
#print axioms Beckhoff.beckhoff_square_zero
#print axioms Beckhoff.beckhoff_local
#print axioms Beckhoff.beckhoff_trace
#print axioms Beckhoff.beckhoff_trace_C
#print axioms Beckhoff.beckhoff_uniform_algebra
