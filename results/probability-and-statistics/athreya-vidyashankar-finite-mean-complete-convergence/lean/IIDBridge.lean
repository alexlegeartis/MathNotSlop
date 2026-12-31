import RowCylinder

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Branching
universe u
variable {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {A:Offspring}

/-- The actual full independence identity follows from the conventional
finite-dimensional product law. On the future sigma algebra the two
finite measures agree on the generating pi-system of cylinders, hence
are identical. Equality of integrals then follows by trimming. -/
theorem row_factor_derived (J:FiniteIIDArray A Ω μ) (n k:ℕ) (x:Row k) (f:Ω→E)
    (hf:FutureMeasurable J.X (n+1) f):
    (∫⁻ ω in rowSet J.X n k x,f ω ∂μ)=rowMass A k x*(∫⁻ ω,f ω ∂μ):=by
  have hle:futureSigma J.X (n+1)≤(inferInstance:MeasurableSpace Ω):=future_ambient J.X J.measurable_X (n+1)
  let c:=rowMass A k x
  let S:=rowSet J.X n k x
  let ν:= (μ.restrict S).trim hle
  let ρ:= (c • μ).trim hle
  have hm : ν=ρ := by
    refine @Measure.ext_of_generateFrom_of_iUnion Ω (futureSigma J.X (n+1)) ν ρ (futureCylinders J.X (n+1)) (fun _:ℕ=>univ) ?_ ?_ ?_ ?_ ?_ ?_
    · exact future_generated J.X (n+1)
    · exact future_isPi J.X (n+1)
    · ext ω; constructor
      · intro _; trivial
      · intro _; exact Set.mem_iUnion.mpr ⟨0,Set.mem_univ _⟩
    · intro i
      exact future_univ J.X (n+1)
    · intro i
      change (μ.restrict S).trim hle univ≠⊤
      rw [trim_measurableSet_eq hle (@MeasurableSet.univ Ω (futureSigma J.X (n+1))),Measure.restrict_apply (@MeasurableSet.univ Ω (inferInstance:MeasurableSpace Ω)),univ_inter]
      exact ne_top_of_le_ne_top (by simp : μ univ≠⊤) (measure_mono (subset_univ S))
    · intro C hC
      have hc:@MeasurableSet Ω (futureSigma J.X (n+1)) C:=future_cylinder_measurable J.X (n+1) hC
      change (μ.restrict S).trim hle C=(c • μ).trim hle C
      rw [trim_measurableSet_eq hle hc,trim_measurableSet_eq hle hc,Measure.restrict_apply (hle _ hc),Measure.smul_apply,smul_eq_mul]
      exact row_indep_future_cyl J n k x hC
  calc
    _=∫⁻ ω,f ω ∂ν:=(lintegral_trim hle hf).symm
    _=∫⁻ ω,f ω ∂ρ:=by rw [hm]
    _=∫⁻ ω,f ω ∂(c • μ):=lintegral_trim hle hf
    _=_:=by rw [lintegral_smul_measure,smul_eq_mul]

/-- Conversion from the conventional independent array definition to
the internal row-factor interface. No extra measure-theoretic theorem
is now an external premise. -/
def FiniteIIDArray.toIID (J:FiniteIIDArray A Ω μ):IIDArray A Ω μ where
  X:=J.X
  measurable_X:=J.measurable_X
  coordinate_law:=finite_coordinate_law J
  row_factor:=row_factor_derived J

#print axioms row_factor_derived
#print axioms FiniteIIDArray.toIID
end Branching
