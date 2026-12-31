import HeatFormula
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
def kernel (t x y : ℝ) : ℝ :=
  (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-(x-y)^2/(4*t))
theorem kernel_nonneg (t x y : ℝ) : 0 ≤ kernel t x y := by unfold kernel; positivity
theorem kernel_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) : Integrable (kernel t x) := by
  have hh : Integrable (fun y : ℝ => Real.exp (-(4*t)⁻¹*y^2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hc := (integrable_comp_sub_left (fun y : ℝ => Real.exp (-(4*t)⁻¹*y^2)) x).2 hh
  have heq : kernel t x = fun y => (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-(4*t)⁻¹*(x-y)^2) := by
    funext y
    unfold kernel
    congr 2
    ring
  rw [heq]
  exact hc.const_mul _
theorem heat_sum (gauss : GaussianCosIntegral) (β b : ℝ) {t : ℝ} (ht : 0 < t) :
    heat t (g β b) = U β b t := by
  funext x
  let F : ℕ → ℝ → ℝ := fun k y => kernel t x y * f β b k y
  let bound : ℕ → ℝ → ℝ := fun k y => A k * kernel t x y
  have hk := kernel_integrable ht x
  have hFm : ∀ k, AEStronglyMeasurable (F k) volume := fun k => by
    exact (hk.aestronglyMeasurable.mul (continuous_f β b k).aestronglyMeasurable)
  have hb : ∀ k, ∀ᵐ y ∂volume, ‖F k y‖ ≤ bound k y := by
    intro k
    filter_upwards with y
    simp only [F,bound,Real.norm_eq_abs,abs_mul,abs_of_nonneg (kernel_nonneg t x y)]
    rw [mul_comm (A k)]
    exact mul_le_mul_of_nonneg_left (f_bound β b k y) (kernel_nonneg t x y)
  have hbs : ∀ᵐ y ∂volume, Summable (fun k => bound k y) := ae_of_all _ fun y =>
    A_sum.mul_right _
  have hbi : Integrable (fun y => ∑' k, bound k y) volume := by
    have heq : (fun y => ∑' k, bound k y) = fun y => (∑' k, A k)*kernel t x y := by
      funext y; simp [bound,tsum_mul_right]
    rw [heq]
    exact hk.const_mul _
  have hlim : ∀ᵐ y ∂volume, HasSum (fun k => F k y) (kernel t x y*g β b y) :=
    ae_of_all _ fun y => (f_summable β b y).hasSum.mul_left _
  have h := hasSum_integral_of_dominated_convergence bound hFm hb hbs hbi hlim
  change heat t (g β b) x = ∑' k, u β b t k x
  rw [show heat t (g β b) x = ∫ y, kernel t x y*g β b y by rfl, ← h.tsum_eq]
  apply tsum_congr
  intro k
  exact heat_packet gauss (R_pos β b k) ht x
end
end BCI
