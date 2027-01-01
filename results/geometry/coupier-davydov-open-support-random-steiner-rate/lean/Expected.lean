import IIDProcess
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

/-- Fubini under the finite-prefix product law provides the exact expected
one-step decrease. No regular conditional distributions are assumed. -/
theorem expected_step {d} {R} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    (mPrior : CDVolumeLipschitz d) (hR : 1≤R)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (Sphere d)} [IsProbabilityMeasure ν] {U : ℕ→Ω→Sphere d}
    (hU : IID μ ν U) (n : ℕ) {ε α : ℝ} (hα : 0≤α)
    (hstep : ∀ K : State d R, ε≤deficit K.val → α≤∫ v,loss S v K ∂ν) :
    α*μ.real {ω | ε≤energy S K0 U n ω} ≤
      (∫ ω,energy S K0 U n ω ∂μ) - (∫ ω,energy S K0 U (n+1) ω ∂μ) := by
  let η : Measure (Fin n→Sphere d) := Measure.pi (fun _=>ν)
  haveI : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>ν)))
  let F : Sphere d × (Fin n→Sphere d) → ℝ := fun p=>loss S p.1 (evalPrefix S K0 n p.2)
  have hF : Measurable F := (loss_continuous mPrior hR S).measurable.comp
    (measurable_fst.prodMk ((evalPrefix_meas S K0 n).comp measurable_snd))
  have hiF : Integrable F (ν.prod η) := by
    refine (integrable_const (R^2*κ d)).mono hF.aestronglyMeasurable (Eventually.of_forall fun p=>?_)
    rw [Real.norm_of_nonneg (loss_nonneg hR S p.1 (evalPrefix S K0 n p.2)),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg R) (κ_pos d).le)]
    exact loss_bounded hR S p.1 (evalPrefix S K0 n p.2)
  let joint := fun ω=>(U n ω,observations U n ω)
  have hJoint : Measurable joint := (hU.1 n).prodMk (prefix_meas hU.1 n)
  have hmap := split_prefix_map hU n
  change μ.map joint=ν.prod η at hmap
  have he : (∫ ω, F (joint ω) ∂μ) = ∫ p,F p ∂ν.prod η := by
    have hh := integral_map hJoint.aemeasurable (f:=F) (μ:=μ) hF.aestronglyMeasurable
    rw [hmap] at hh
    exact hh.symm
  have he' : (∫ p,F p ∂ν.prod η) = ∫ p, ∫ u, F (u,p) ∂ν ∂η :=
    integral_prod_symm _ hiF
  have hleft : (∫ ω,F (joint ω) ∂μ) =
      (∫ ω,energy S K0 U n ω ∂μ) - (∫ ω,energy S K0 U (n+1) ω ∂μ) := by
    rw [← integral_sub (energy_integrable S K0 mPrior hR hU.1 n)
      (energy_integrable S K0 mPrior hR hU.1 (n+1))]
    rfl
  let A : Set (Fin n→Sphere d) := {p|ε≤deficit (evalPrefix S K0 n p).val}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    ((deficit_continuous mPrior hR).measurable.comp (evalPrefix_meas S K0 n))
  have hAeq : η A = μ {ω|ε≤energy S K0 U n ω} := by
    change Measure.pi (fun _ : Fin n=>ν) A = _
    rw [← hU.2 n,Measure.map_apply (prefix_meas hU.1 n) hA]
    rfl
  have hAi : Integrable (A.indicator (fun _=>α)) η := (integrable_const α).indicator hA
  have hpoint (p : Fin n→Sphere d) : A.indicator (fun _=>α) p ≤ ∫ u,F (u,p) ∂ν := by
    by_cases h : p∈A
    · rw [indicator_of_mem h]; exact hstep _ h
    · rw [indicator_of_notMem h]
      exact integral_nonneg (fun u=>loss_nonneg hR S u (evalPrefix S K0 n p))
  have hint := integral_mono hAi hiF.integral_prod_right hpoint
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul] at hint
  change (η A).toReal*α≤_ at hint
  rw [hAeq,mul_comm] at hint
  rw [← hleft,he,he']
  exact hint

end
end Steiner
