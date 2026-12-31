import HeatSeries
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
theorem gaussian_norm (gauss : GaussianCosIntegral) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (c : ℝ) :
    eLpNorm (fun x : ℝ => Real.exp (-a*(x-c)^2)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal ((Real.sqrt (Real.pi/(p*a)))^(1/p)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp.ne', hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have hpow (x : ℝ) : ‖Real.exp (-a*(x-c)^2)‖ₑ ^ p =
      ENNReal.ofReal (Real.exp (-(p*a)*(x-c)^2)) := by
    rw [Real.enorm_eq_ofReal (Real.exp_nonneg _), ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp.le,
      ← Real.exp_mul]
    congr 2
    ring
  simp_rw [hpow]
  have hi : Integrable (fun x : ℝ => Real.exp (-(p*a)*(x-c)^2)) := by
    have h := (integrable_comp_sub_left (fun x : ℝ => Real.exp (-(p*a)*x^2)) c).2
      (integrable_exp_neg_mul_sq (show 0 < p*a by positivity))
    rw [show (fun x : ℝ => Real.exp (-(p*a)*(x-c)^2)) = (fun x => Real.exp (-(p*a)*(c-x)^2)) by
      funext x; congr 2; ring]
    exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => Real.exp_nonneg _)]
  have heq : ∫ x : ℝ, Real.exp (-(p*a)*(x-c)^2) = Real.sqrt (Real.pi/(p*a)) := by
    simpa using gauss (p*a) c 0 c (by positivity)
  rw [heq, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by positivity)]
theorem gaussian_norm_width (gauss : GaussianCosIntegral) {p r Q : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hQ : 0 < Q) (c : ℝ) :
    eLpNorm (fun x : ℝ => Real.exp (-(x-c)^2/(r^2*Q))) (ENNReal.ofReal p) volume =
      ENNReal.ofReal ((Real.sqrt (Real.pi/p) * r * Real.sqrt Q)^(1/p)) := by
  have heq : (fun x : ℝ => Real.exp (-(x-c)^2/(r^2*Q))) =
    fun x => Real.exp (-(r^2*Q)⁻¹*(x-c)^2) := by
    funext x; congr 1; ring
  rw [heq, gaussian_norm gauss hp (by positivity [hr,hQ])]
  have h : Real.pi/(p*(r^2*Q)⁻¹) = Real.pi/p*r^2*Q := by field_simp
  rw [h, Real.sqrt_mul (by positivity : 0 ≤ Real.pi/p*r^2),
    Real.sqrt_mul (by positivity : 0 ≤ Real.pi/p), Real.sqrt_sq hr.le]
end
end BCI
