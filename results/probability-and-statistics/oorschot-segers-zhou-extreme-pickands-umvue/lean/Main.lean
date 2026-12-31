import Scale
import Three
import Continuity

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace Pickands

/-- All estimator-specific conclusions are checked against the real iid GP
model. Only the explicitly typed classical exponential-distribution
theorems in Model.KnownExp remain external mathematical inputs. -/
theorem verified_pair_triple_unbiased (E:KnownExp) {n:ℕ} (hn:3≤n):
    Unbiased n (V n) ∧ Unbiased n (U n) :=
  ⟨V_unbiased E hn,U_unbiased E hn⟩

theorem verified_variance_gap_limit (E:KnownExp) {n:ℕ} (hn:3≤n):
    Tendsto (fun γ:ℝ=>(variance (gpSample n γ) (U n)-variance (gpSample n γ) (V n))/γ^2)
      atTop (𝓝 (((n:ℝ)+1)*(7*(n:ℝ)-11)/(15*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)))) :=
  variance_gap_limit E verifiedVarianceContinuity hn

theorem verified_eventual_variance (E:KnownExp) {n:ℕ} (hn:3≤n):
    ∀ᶠ γ:ℝ in atTop,
      variance (gpSample n γ) (V n)<variance (gpSample n γ) (U n) :=
  eventual_V_better E verifiedVarianceContinuity hn

theorem verified_not_umvue (E:KnownExp) {n:ℕ} (hn:3≤n):
    ¬UMVUE n (U n) :=
  not_umvue E verifiedVarianceContinuity hn

theorem verified_three (E:KnownExp) (γ:ℝ):
    variance (gpSample 3 γ) (V 3)<variance (gpSample 3 γ) (U 3) :=
  strict_three E γ

theorem verified_common_scale (E:KnownExp) {n:ℕ} (hn:3≤n):
    ∀ᶠ γ:ℝ in atTop,∀ c:ℝ,0<c→
      variance (scaledSample n γ c) (V n)<variance (scaledSample n γ c) (U n) :=
  scale_eventual_better E verifiedVarianceContinuity hn

#print axioms verified_pair_triple_unbiased
#print axioms verified_variance_gap_limit
#print axioms verified_eventual_variance
#print axioms verified_not_umvue
#print axioms verified_three
#print axioms verified_common_scale
#print axioms gp_survival
#print axioms gp_beyond_endpoint
#print axioms scale_statistics
end Pickands
