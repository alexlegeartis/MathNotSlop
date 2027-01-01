import RealTarget
import SourceModel

namespace Mir
open Set Cardinal Filter Topology

/-- Entire note: the literal real convergent sequence is simultaneously
a continuous open and closed image of a separable relatively locally finite
Hausdorff space of cardinality continuum, with finite isolated nonzero fibers. -/
theorem answer :
    T2Space X ∧ TopologicalSpace.SeparableSpace X ∧ RelLocFinite X ∧ #X=𝔠 ∧
    ∃ f : X→RealSeq, Function.Surjective f ∧ Continuous f ∧
      IsOpenMap f ∧ IsClosedMap f ∧
      ∀ y : RealSeq, y.val≠0 → (f ⁻¹' {y}).Finite ∧
        ∀ x : X, f x=y → IsOpen ({x}:Set X) := by
  refine ⟨inferInstance,inferInstance,domain_RLF,domain_size,
    realMap,realMap_surj,realMap_continuous,realMap_open,realMap_closed,?_⟩
  intro y hy
  exact ⟨realMap_finite_nonzero_fiber y hy,realMap_isolated_nonzero_fiber y hy⟩

/-- The non-relatively-locally-finite target is exactly the source's sequence. -/
theorem exact_target :
    (∀ x : ℝ,x∈Y ↔ x=0 ∨ ∃ n : ℕ,0<n ∧ x=1/(n:ℝ)) ∧
    ¬RelLocFinite RealSeq :=
  ⟨Y_exact,realSeq_not_RLF⟩

/-- The noncompact zero fiber distinguishes this example from compact-fiber maps. -/
theorem real_noncompact_zero : ¬ IsCompact (realMap ⁻¹' {toY Seq.lim}) := by
  rw [real_fiber_eq]
  exact seq_noncompact_zero

/-- The fiber is closed and discrete with its subspace topology. -/
theorem real_zero_closed_discrete : IsClosed (realMap ⁻¹' {toY Seq.lim}) ∧
    ∀ x ∈ realMap ⁻¹' {toY Seq.lim}, ∃ U : Set X,
      IsOpen U ∧ U ∩ (realMap ⁻¹' {toY Seq.lim})={x} := by
  refine ⟨isClosed_singleton.preimage realMap_continuous,?_⟩
  rw [real_fiber_eq]
  intro x hx
  cases x with
  | inl d => exact False.elim (by simpa [seqMap] using hx)
  | inr p =>
    refine ⟨Basic p (core p) 0 [],basic_open p _ _ _ (core_valid p) good_nil,?_⟩
    ext y
    cases y with
    | inl d => simp [seqMap]
    | inr q => simp [seqMap]

/-- The nonisolated points that contradict the claimed net criterion:
every neighborhood of any of them contains an isolated point. -/
theorem p_has_other (p : P) (U : Set X) (hU : U∈𝓝 (Sum.inr p : X)) :
    ∃ d : D, (Sum.inl d : X)∈U := by
  obtain ⟨V,hVU,hV,hp⟩ := mem_nhds_iff.mp hU
  obtain ⟨A,N,L,hA,hL,hsub⟩ := open_basis hV p hp
  obtain ⟨d,hd⟩ := core_nonempty hA
  exact ⟨d,hVU (hsub (inl_basic.mpr (Or.inl hd)))⟩

/-- The actual target sequence converges and has no convergent lift on its
natural-number index set. -/
theorem real_no_lift :
    Tendsto (toY ∘ Seq.point) atTop (𝓝 (toY Seq.lim)) ∧
    ¬ ∃ (v : ℕ→X) (a : X), Tendsto v atTop (𝓝 a) ∧
      (∀ n,realMap (v n)=toY (Seq.point n)) := by
  refine ⟨toY_continuous.continuousAt.tendsto.comp seq_tendsto,?_⟩
  rintro ⟨v,a,ht,hv⟩
  exact seq_no_lift ⟨v,a,ht,fun n ↦ toY_inj (hv n)⟩

/-- Pareek (2010), Theorem 3, is false with its exact Hausdorff and
open-neighborhood hypotheses, for the explicit real target. -/
theorem real_preservation_counterexample : T2Space X ∧ T2Space RealSeq ∧
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x∈U ∧ FinitelyLocated U) ∧
    Function.Surjective realMap ∧ Continuous realMap ∧ IsOpenMap realMap ∧ IsClosedMap realMap ∧
    ¬ (∀ y : RealSeq, ∃ V : Set RealSeq, IsOpen V ∧ y∈V ∧ FinitelyLocated V) :=
  ⟨inferInstance,inferInstance,RLF_open_iff.mp domain_RLF,realMap_surj,
    realMap_continuous,realMap_open,realMap_closed,
    fun h ↦ realSeq_not_RLF (RLF_open_iff.mpr h)⟩

#print axioms Mir.answer
#print axioms Mir.exact_target
#print axioms Mir.real_noncompact_zero
#print axioms Mir.real_zero_closed_discrete
#print axioms Mir.p_has_other
#print axioms Mir.real_no_lift
#print axioms Mir.real_preservation_counterexample
#print axioms Mir.RLF_open_iff
#print axioms Mir.no_injective_sequence
#print axioms Mir.domain_size
#print axioms Mir.domain_RLF
#print axioms Mir.outside_accumulation
#print axioms Mir.two_selected
#print axioms Mir.filler_tail
#print axioms Mir.realMap_open
#print axioms Mir.realMap_closed
#print axioms Mir.toY_homeomorph
end Mir
