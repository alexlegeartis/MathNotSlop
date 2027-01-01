import CoreResult
import GeometryScope

namespace Sakata
open Set MeasureTheory Real
noncomputable section

/-- The spatial dimension in the source is arbitrary, with d ≥ 3.
    The boundary certificate gives a smooth regular defining function and a
    strictly positive directional Hessian, in the Euclidean coordinates of X n. -/
theorem counterexample_exact_dimension (hp : PrekopaInput) (d : ℕ) (hd : 3 ≤ d) :
    ∃ n : ℕ, Module.finrank ℝ (X n) = d ∧
    ∃ (K : Set (X n)) (a b δ₀ σ : ℝ), Body K ∧ StrictConvex ℝ K ∧
    (∃ F : X n → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F ∧
      K = {x | F x ≤ 1} ∧ frontier K = {x | F x = 1} ∧
      (∀ x, F x = 1 → fderiv ℝ F x ≠ 0) ∧
      (∀ x v, v ≠ 0 → ∃ D : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s : ℝ => F (x+s•v)) (D t) t) ∧
        ∃ q, HasDerivAt D q 0 ∧ 0 < q)) ∧
    0 < a ∧ 0 < b ∧ 0 < δ₀ ∧ δ₀ < σ ∧
    (∀ r, AnalyticAt ℝ (kernel a b δ₀ σ) r) ∧
    (∀ r, 0 < kernel a b δ₀ σ r) ∧
    StrictAntiOn (kernel a b δ₀ σ) (Ioi 0) ∧
    StrictMonoOn (fun r => deriv (kernel a b δ₀ σ) r/r) (Ioi 0) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ r ∈ Ioo (0:ℝ) 1,
      |kernel a b δ₀ σ r| ≤ M ∧ |deriv (kernel a b δ₀ σ) r| ≤ M) ∧
    ∃ x y : X n, x ≠ y ∧
      (∀ u, radialPotential K (kernel a b δ₀ σ) u ≤ radialPotential K (kernel a b δ₀ σ) x) ∧
      (∀ u, radialPotential K (kernel a b δ₀ σ) u ≤ radialPotential K (kernel a b δ₀ σ) y) := by
  obtain ⟨K,a,b,δ₀,σ,hK,hstrict,hcur,rest⟩ := counterexample hp (d-3)
  refine ⟨d-3,?_,K,a,b,δ₀,σ,hK,hstrict,curved_frontier hcur,rest⟩
  rw [X_finrank]
  omega

end
end Sakata

#print axioms Sakata.counterexample_exact_dimension
#print axioms Sakata.counterexample
#print axioms Sakata.radial_actual
#print axioms Sakata.full_dom
#print axioms Sakata.axial_formula
#print axioms Sakata.S_actual
#print axioms Sakata.Lh_actual
#print axioms Sakata.upper_eventual
#print axioms Sakata.lower_eventual
#print axioms Sakata.Lh_eventual
#print axioms Sakata.largeBarrier
#print axioms Sakata.robustExchange
#print axioms Sakata.smooth_regular
#print axioms Sakata.smooth_strict_convex
#print axioms Sakata.curved_frontier
#print axioms Sakata.missing_lim
#print axioms Sakata.perturb_bound
#print axioms Sakata.kernel_analytic
#print axioms Sakata.kernel_ratio_strict
#print axioms Sakata.kernel_nearzero
