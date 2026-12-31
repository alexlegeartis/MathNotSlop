import Baire
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
abbrev Hilbert := lp (fun _ : ℕ => ℂ) 2
def basisVec (n : ℕ) : Hilbert := lp.single 2 n 1
theorem basisVec_orthonormal : Orthonormal ℂ basisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold basisVec
  rw [lp.inner_single_left,lp.single_apply]
  split <;> simp_all [eq_comm]
theorem Hilbert_infinite : ¬FiniteDimensional ℂ Hilbert := by
  intro hi
  letI : FiniteDimensional ℂ Hilbert := hi
  exact Module.Finite.not_linearIndependent_of_infinite basisVec basisVec_orthonormal.linearIndependent
theorem Hilbert_span_dense : Dense (Submodule.span ℂ (range basisVec) : Set Hilbert) := by
  intro x
  have hh := lp.hasSum_single (p:=2) (by norm_num) x
  apply mem_closure_of_tendsto hh
  exact Eventually.of_forall fun s => Submodule.sum_mem _ (fun i hi => by
    have h : lp.single 2 i (x i) = (x i) • basisVec i := by
      ext j
      simp only [lp.single_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,basisVec]
      by_cases h : j=i <;> simp [Pi.single_apply,h]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
instance : SeparableSpace Hilbert :=
  Hilbert_span_dense.isSeparable_iff.mp ((countable_range basisVec).isSeparable.span (R:=ℂ))
instance A_separable (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [SeparableSpace H] :
    SeparableSpace (A H) :=
  (show Function.Surjective (fun z : ℂ×H => make z.1 z.2) from fun a =>
    ⟨(scalar a,vec a),make_scalar_vec a⟩).denseRange.separableSpace make_cont
theorem no_first_countable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (q : QData B Hilbert) (hw : WeakSubseq Hilbert) :
    ¬ @FirstCountableTopology (Id B) (tauInf B) ∧
    ¬ @FirstCountableTopology (Id B) (tauC B) := by
  constructor
  · intro h
    letI : TopologicalSpace (Id B) := tauInf B
    letI : FirstCountableTopology (Id B) := h
    exact no_countable_Inf q Hilbert_infinite hw inferInstance
  · intro h
    letI : TopologicalSpace (Id B) := tauC B
    letI : FirstCountableTopology (Id B) := h
    exact no_countable_C q Hilbert_infinite hw inferInstance
theorem no_second_countable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (q : QData B Hilbert) (hw : WeakSubseq Hilbert) :
    ¬ @SecondCountableTopology (Id B) (tauInf B) ∧
    ¬ @SecondCountableTopology (Id B) (tauC B) := by
  constructor
  · intro h
    letI : TopologicalSpace (Id B) := tauInf B
    letI : SecondCountableTopology (Id B) := h
    exact (no_first_countable q hw).1 inferInstance
  · intro h
    letI : TopologicalSpace (Id B) := tauC B
    letI : SecondCountableTopology (Id B) := h
    exact (no_first_countable q hw).2 inferInstance
theorem square_zero_counterexample (hw : WeakSubseq Hilbert) :
    ¬ @FirstCountableTopology (Id (A Hilbert)) (tauInf (A Hilbert)) ∧
    ¬ @FirstCountableTopology (Id (A Hilbert)) (tauC (A Hilbert)) ∧
    ¬ @SecondCountableTopology (Id (A Hilbert)) (tauInf (A Hilbert)) ∧
    ¬ @SecondCountableTopology (Id (A Hilbert)) (tauC (A Hilbert)) :=
  ⟨(no_first_countable (idQ Hilbert) hw).1,(no_first_countable (idQ Hilbert) hw).2,
    no_second_countable (idQ Hilbert) hw⟩
example : CompleteSpace (A Hilbert) := inferInstance
example : SeparableSpace (A Hilbert) := inferInstance
end
end Beckhoff
