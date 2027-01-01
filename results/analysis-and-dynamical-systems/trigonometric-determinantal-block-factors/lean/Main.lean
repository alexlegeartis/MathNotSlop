module
public import FullGrid
public import Dependence
public import Two
public import FrequencyDegree
@[expose] public section
open scoped ENNReal Matrix
open MeasureTheory
namespace TDBF
universe u v

/-- Only explicitly cited, general classical results, in their actual
measure/operator models. No proposition specific to the constructed symbol
or its determinants is an external input. -/
structure KnownResults : Prop where
  existence : DPPExistence
  partialFractions : PartialFractionPole
  resolvent : ∀ {B : Type u} [MeasurableSpace B] (ρ : Measure B) [IsProbabilityMeasure ρ],
    BoundaryResolvent (L2 ρ)
  peripheral : ∀ {B : Type u} [MeasurableSpace B] (ρ : Measure B) [IsProbabilityMeasure ρ],
    CompactPeripheralRoots ρ
  kernelPath : ∀ {B : Type u} [MeasurableSpace B] (ρ : Measure B) [IsProbabilityMeasure ρ],
    KernelPath ρ

/-- The actual answer for every degree m=k+2 and dimension d+1, on the
canonical configuration space, excluding every finite-offset rule over
every measurable input alphabet and underlying probability space.
The two question statements are obtained by d=0 and arbitrary d. -/
theorem main_result (H : KnownResults.{u}) (k d : ℕ) :
    ∃ η : Measure (Grid d→Bool), IsProbabilityMeasure η ∧ Stationary η ∧
      DPP η (fun i x=>x i) (axisKernel (trig k)) ∧
      (∀ (A : Type u) (Ω : Type v) [MeasurableSpace A] [MeasurableSpace Ω]
        (ν : Measure A) (μ : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
        (L : IIDLaw ν μ (Grid d)) (q : ℕ) (a : Fin q→Grid d)
        (g : (Fin q→A)→Bool), Measurable g →
        Measure.map (fun ω i=>g (fun j=>L.U (i+a j) ω)) μ ≠ η) := by
  obtain ⟨η,hη,hs,hD⟩ := counterexample_exists H.existence k d
  refine ⟨η,hη,hs,hD,?_⟩
  intro A Ω _ _ ν μ _ _ L q a g hg
  exact no_grid_realization k d q η hD L a g hg H.partialFractions
    (fun s t=>H.resolvent _) (fun s t=>H.peripheral _) (fun s t=>H.kernelPath _)

/-- Exact source symbol facts: even, real [0,1] and degree exactly m. -/
theorem main_symbol (k : ℕ) :
    (∀ z : ℂ, ‖z‖=1 → 0≤symbol k z ∧ symbol k z≤1) ∧
    (∀ z : ℂ, symbol k (star z)=symbol k z) ∧
    ((trig k).coeff (2+k:ℕ)≠0) ∧
    (∀ j : ℤ, ((2+k:ℕ):ℤ)<j ∨ j< -((2+k:ℕ):ℤ) → (trig k).coeff j=0) :=
  ⟨fun z hz=>⟨symbol_nonneg k z,symbol_le_one k hz⟩,symbol_even k,
    trig_top_ne_zero k,trig_band k⟩

#print axioms TDBF.main_result
#print axioms TDBF.main_symbol
#print axioms TDBF.p_eq
#print axioms TDBF.no_dpp_factor_oneD
#print axioms TDBF.no_grid_realization
#print axioms TDBF.degree_two_run
#print axioms TDBF.band_moments
#print axioms TDBF.coeff_determinant
#print axioms TDBF.runPoly_two_degree
#print axioms TDBF.no_kernel_moment
end TDBF
