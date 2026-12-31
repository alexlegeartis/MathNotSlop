import GenSeparable
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def EvalClosure (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Subalgebra ℂ C(K H,ℂ) := (Algebra.adjoin ℂ (range ev)).topologicalClosure
theorem uniform_eq_evalClosure [CompleteSpace H] (hc : CauchyCoeff) :
    UniformAlg H=EvalClosure H := by
  apply le_antisymm
  · intro f hf
    obtain ⟨p,hp⟩ := hf
    rw [← hp]
    let T := (EvalClosure H).comap (AlgHom.fst ℂ C(K H,ℂ) (A H))
    have ht : IsClosed (T : Set (JetPair H)) :=
      (Subalgebra.isClosed_topologicalClosure _).preimage continuous_fst
    have hP : P H≤T := Algebra.adjoin_le (by
      rintro x ⟨h,rfl⟩
      exact Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (mem_range_self h)))
    have hh := Subalgebra.topologicalClosure_minimal hP ht p.2
    exact hh
  · apply Subalgebra.topologicalClosure_minimal _ (uniform_closed hc)
    exact Algebra.adjoin_le (by rintro x ⟨h,rfl⟩; exact ev_mem_uniform h)
theorem uniform_separable [CompleteSpace H] [SeparableSpace H] (hc : CauchyCoeff) :
    SeparableSpace (UniformAlg H) := by
  rw [uniform_eq_evalClosure hc]
  exact closure_adjoin_separable (isSeparable_range ev_continuous)
def basisEval : ℕ→C(K Hilbert,ℂ) := ev ∘ basisVec
def BasisClosure : Subalgebra ℂ C(K Hilbert,ℂ) :=
  (Algebra.adjoin ℂ (range basisEval)).topologicalClosure
theorem eval_basis_closure : EvalClosure Hilbert=BasisClosure := by
  apply le_antisymm
  · apply Subalgebra.topologicalClosure_minimal _ (Subalgebra.isClosed_topologicalClosure _)
    apply Algebra.adjoin_le
    rintro f ⟨h,rfl⟩
    let L : Hilbert→ₗ[ℂ]C(K Hilbert,ℂ) :=
      ⟨⟨ev,ev_add⟩,ev_smul⟩
    let T := BasisClosure.toSubmodule.comap L
    have ht : IsClosed (T : Set Hilbert) :=
      (Subalgebra.isClosed_topologicalClosure _).preimage ev_continuous
    have hspan : Submodule.span ℂ (range basisVec)≤T := Submodule.span_le.mpr (by
      rintro x ⟨n,rfl⟩
      exact Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (mem_range_self (f:=basisEval) n)))
    have hh := Hilbert_span_dense h
    exact closure_minimal hspan ht hh
  · apply Subalgebra.topologicalClosure_minimal _ (Subalgebra.isClosed_topologicalClosure _)
    exact Algebra.adjoin_le (by
      rintro f ⟨n,rfl⟩
      exact Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (mem_range_self (f:=ev) (basisVec n))))
theorem uniform_eq_basisClosure (hc : CauchyCoeff) : UniformAlg Hilbert=BasisClosure :=
  (uniform_eq_evalClosure hc).trans eval_basis_closure
theorem uniform_complete [CompleteSpace H] (hc : CauchyCoeff) : CompleteSpace (UniformAlg H) :=
  (uniform_closed hc).completeSpace_coe
set_option maxHeartbeats 1000000 in
theorem uniform_counterexample (hw : WeakSubseq Hilbert) (hc : CauchyCoeff) :
    ¬ @FirstCountableTopology (Id (UniformAlg Hilbert)) (tauInf (UniformAlg Hilbert)) ∧
    ¬ @FirstCountableTopology (Id (UniformAlg Hilbert)) (tauC (UniformAlg Hilbert)) ∧
    ¬ @SecondCountableTopology (Id (UniformAlg Hilbert)) (tauInf (UniformAlg Hilbert)) ∧
    ¬ @SecondCountableTopology (Id (UniformAlg Hilbert)) (tauC (UniformAlg Hilbert)) :=
  ⟨(no_first_countable (uniformQ (H:=Hilbert) hc) hw).1,(no_first_countable (uniformQ (H:=Hilbert) hc) hw).2,
    no_second_countable (uniformQ (H:=Hilbert) hc) hw⟩
end
end Beckhoff
