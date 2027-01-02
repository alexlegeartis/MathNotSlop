import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
namespace Qi
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def mom (z : Ω→ℝ) (μ : Measure Ω) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ u, z u ^ k * Real.exp (t * z u) ∂μ
noncomputable def rat (z : Ω→ℝ) (μ : Measure Ω) (k : ℕ) (t : ℝ) : ℝ :=
  mom z μ k t / mom z μ 0 t
noncomputable def mean (z : Ω→ℝ) (μ : Measure Ω) (t : ℝ) : ℝ := rat z μ 1 t
noncomputable def variance (z : Ω→ℝ) (μ : Measure Ω) (t : ℝ) : ℝ :=
  rat z μ 2 t - (rat z μ 1 t)^2
noncomputable def skew (z : Ω→ℝ) (μ : Measure Ω) (t : ℝ) : ℝ :=
  rat z μ 3 t - 3*rat z μ 1 t*rat z μ 2 t + 2*(rat z μ 1 t)^3
noncomputable def fourth (z : Ω→ℝ) (μ : Measure Ω) (t : ℝ) : ℝ :=
  rat z μ 4 t - 4*rat z μ 1 t*rat z μ 3 t - 3*(rat z μ 2 t)^2 +
    12*(rat z μ 1 t)^2*rat z μ 2 t - 6*(rat z μ 1 t)^4
noncomputable def K (z : Ω→ℝ) (μ : Measure Ω) (t : ℝ) : ℝ := Real.log (mom z μ 0 t)
def Full (z : Ω→ℝ) (μ : Measure Ω) : Prop := ∀ t : ℝ, t ∈ interior (integrableExpSet z μ)
lemma bounded_full {z : Ω→ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : ℝ} (hz : Measurable z) (hb : ∀ᵐ u ∂μ, |z u| ≤ B) : Full z μ := by
  have H (t : ℝ) : Integrable (fun u => Real.exp (t*z u)) μ := by
    refine Integrable.of_bound (by fun_prop : AEStronglyMeasurable (fun u => Real.exp (t*z u)) μ)
      (Real.exp (|t| * B)) ?_
    filter_upwards [hb] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc t*z u ≤ |t*z u| := le_abs_self _
      _ = |t| * |z u| := abs_mul _ _
      _ ≤ |t| * B := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have E : integrableExpSet z μ = univ := eq_univ_of_forall H
  intro t
  rw [E,interior_univ]; exact mem_univ _
variable {z : Ω→ℝ} {μ : Measure Ω}
lemma mom_zero (t : ℝ) : mom z μ 0 t = mgf z μ t := by simp [mom,mgf]
lemma mom_pos (hf : Full z μ) (hn : μ ≠ 0) (t : ℝ) : 0 < mom z μ 0 t := by
  rw [mom_zero]
  exact mgf_pos' hn (integrable_of_mem_integrableExpSet (interior_subset (hf t)))
lemma momD (hf : Full z μ) (k : ℕ) (t : ℝ) :
    HasDerivAt (mom z μ k) (mom z μ (k+1) t) t :=
  hasDerivAt_integral_pow_mul_exp_real (hf t) k
lemma ratD (hf : Full z μ) (hn : μ ≠ 0) (k : ℕ) (t : ℝ) :
    HasDerivAt (rat z μ k) (rat z μ (k+1) t - rat z μ k t * rat z μ 1 t) t := by
  have hp := (mom_pos hf hn t).ne'
  have E : (mom z μ (k+1) t * mom z μ 0 t - mom z μ k t * mom z μ 1 t) /
      (mom z μ 0 t)^2 = rat z μ (k+1) t - rat z μ k t * rat z μ 1 t := by
    unfold rat
    field_simp [hp]
    <;> ring
  rw [← E]
  change HasDerivAt (mom z μ k / mom z μ 0) _ t
  exact (momD hf k t).div (momD hf 0 t) hp
lemma KD (hf : Full z μ) (hn : μ ≠ 0) (t : ℝ) :
    HasDerivAt (K z μ) (mean z μ t) t := by
  change HasDerivAt (fun u => Real.log (mom z μ 0 u)) _ t
  exact (momD hf 0 t).log (mom_pos hf hn t).ne'
lemma meanD (hf : Full z μ) (hn : μ ≠ 0) (t : ℝ) :
    HasDerivAt (mean z μ) (variance z μ t) t := by
  change HasDerivAt (rat z μ 1) _ t
  simpa only [variance,pow_two] using ratD hf hn 1 t
lemma varD (hf : Full z μ) (hn : μ ≠ 0) (t : ℝ) :
    HasDerivAt (variance z μ) (skew z μ t) t := by
  have E : rat z μ 3 t - rat z μ 2 t * rat z μ 1 t -
      2 * rat z μ 1 t * (rat z μ 2 t - rat z μ 1 t * rat z μ 1 t) = skew z μ t := by
    unfold skew
    ring
  rw [← E]
  change HasDerivAt (rat z μ 2 - (rat z μ 1)^2) _ t
  have H := (ratD hf hn 2 t).sub ((ratD hf hn 1 t).pow 2)
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using H
lemma skewD (hf : Full z μ) (hn : μ ≠ 0) (t : ℝ) :
    HasDerivAt (skew z μ) (fourth z μ t) t := by
  have H := ((ratD hf hn 3 t).sub (((ratD hf hn 1 t).const_mul 3).mul (ratD hf hn 2 t))).add
      (((ratD hf hn 1 t).pow 3).const_mul 2)
  have E : rat z μ 4 t - rat z μ 3 t * rat z μ 1 t -
      (3*(rat z μ 2 t - rat z μ 1 t*rat z μ 1 t)*rat z μ 2 t +
      3*rat z μ 1 t*(rat z μ 3 t-rat z μ 2 t*rat z μ 1 t)) +
      2*(3*rat z μ 1 t^2*(rat z μ 2 t-rat z μ 1 t*rat z μ 1 t)) = fourth z μ t := by
    unfold fourth
    ring
  rw [← E]
  change HasDerivAt (fun u => rat z μ 3 u - (3*rat z μ 1 u)*rat z μ 2 u + 2*(rat z μ 1 u)^3) _ t
  change HasDerivAt
    (fun u => rat z μ 3 u - (3*rat z μ 1 u)*rat z μ 2 u + 2*(rat z μ 1 u)^3)
    (rat z μ 4 t - rat z μ 3 t * rat z μ 1 t -
      (3*(rat z μ 2 t - rat z μ 1 t*rat z μ 1 t)*rat z μ 2 t +
      3*rat z μ 1 t*(rat z μ 3 t-rat z μ 2 t*rat z μ 1 t)) +
      2*(3*rat z μ 1 t^2*(rat z μ 2 t-rat z μ 1 t*rat z μ 1 t))) t at H
  exact H
lemma K_deriv (hf : Full z μ) (hn : μ ≠ 0) : deriv (K z μ) = mean z μ := by
  funext t; exact (KD hf hn t).deriv
lemma mean_deriv (hf : Full z μ) (hn : μ ≠ 0) : deriv (mean z μ) = variance z μ := by
  funext t; exact (meanD hf hn t).deriv
lemma var_deriv (hf : Full z μ) (hn : μ ≠ 0) : deriv (variance z μ) = skew z μ := by
  funext t; exact (varD hf hn t).deriv
lemma K3 (hf : Full z μ) (hn : μ ≠ 0) : deriv (deriv (deriv (K z μ))) = skew z μ := by
  rw [K_deriv hf hn,mean_deriv hf hn,var_deriv hf hn]
lemma mom_at0 (k : ℕ) : mom z μ k 0 = ∫ u, z u^k ∂μ := by simp [mom]
lemma rat_at0 (k : ℕ) : rat z μ k 0 = (∫ u, z u^k ∂μ)/μ.real univ := by
  rw [rat,mom_at0,mom_at0]; simp
end Qi
