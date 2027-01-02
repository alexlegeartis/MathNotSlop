import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Real Filter
open scoped ENNReal
namespace CMVW
lemma exp_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : ℕ → Ω → ℝ) (_hz : ∀ n, Measurable (z n))
    (hI : ∀ n, Integrable (fun ω => exp (z n ω / 32)) μ)
    (hM : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (∫ ω, exp (z n ω / 32) ∂μ) ≤ C) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, z n ω ≤ 96 * log ((n:ℝ)+1) := by
  obtain ⟨C,_,hC⟩ := hM
  let S := fun n : ℕ => {ω | ((n:ℝ)+1)^3 ≤ exp (z n ω / 32)}
  have bound (n : ℕ) : μ (S n) ≤ ENNReal.ofReal (C * (((n:ℝ)+1)^3)⁻¹) := by
    have a := mul_meas_ge_le_integral_of_nonneg (f:=fun ω => exp (z n ω / 32))
      (Eventually.of_forall fun ω => (exp_pos _).le) (hI n) (((n:ℝ)+1)^3)
    have b : μ.real (S n) ≤ C / ((n:ℝ)+1)^3 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact a.trans (hC n)
    rw [← div_eq_mul_inv]
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ (S n))] using
      ENNReal.ofReal_le_ofReal b
  have p : Summable (fun n : ℕ => C * (((n:ℝ)+1)^3)⁻¹) := by
    have h := (Real.summable_nat_pow_inv (p:=3)).mpr (by decide)
    simpa [Function.comp_def] using (h.comp_injective Nat.succ_injective).mul_left C
  have ss : (∑' n, μ (S n)) ≠ ∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum bound).trans_lt p.tsum_ofReal_lt_top)
  filter_upwards [ae_eventually_notMem ss] with ω h
  filter_upwards [h] with n hn
  have t : exp (z n ω / 32) < ((n:ℝ)+1)^3 := lt_of_not_ge hn
  have r := log_lt_log (exp_pos _) t
  rw [log_exp, log_pow] at r
  norm_num at r
  linarith
end CMVW
