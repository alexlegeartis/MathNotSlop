import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
namespace CMVW
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma martingale_series (F : Filtration ℕ m) (e : ℕ → Ω → ℝ)
    (he : ∀ n, StronglyMeasurable[F (n+1)] (e n))
    (hi : ∀ n, Integrable (fun w => e n w ^ 2) μ)
    (hc : ∀ n, μ[e n | F n] =ᵐ[μ] 0)
    (hs : Summable (fun n => ∫ w, e n w ^ 2 ∂μ)) :
    ∀ᵐ w ∂μ, ∃ c, Tendsto (fun n => ∑ i ∈ range n, e i w) atTop (𝓝 c) := by
  let M : ℕ → Ω → ℝ := fun n w => ∑ i ∈ range n, e i w
  have stepM (n : ℕ) : M (n+1) = M n + e n := by ext; simp [M,sum_range_succ]
  have el (n : ℕ) : MemLp (e n) 2 μ :=
    (memLp_two_iff_integrable_sq ((he n).mono (F.le _)).aestronglyMeasurable).mpr (hi n)
  have ml (n : ℕ) : MemLp (M n) 2 μ := memLp_finsetSum (range n) (f:=e) fun i _ => el i
  have mi (n : ℕ) : Integrable (M n) μ := (ml n).integrable (by norm_num)
  have ma : StronglyAdapted F M := by
    intro n
    induction n with
    | zero =>
      have h : StronglyMeasurable[F 0] (fun _ : Ω => (0:ℝ)) := stronglyMeasurable_const
      simpa [M] using h
    | succ n ih => rw [stepM]; exact (ih.mono (F.mono (Nat.le_succ n))).add (he n)
  have mart : Martingale M F μ := by
    apply martingale_of_condExp_sub_eq_zero_nat ma mi
    intro n
    rw [stepM,add_sub_cancel_left]
    exact hc n
  have ort (n : ℕ) : ∫ w, (M n * e n) w ∂μ = 0 := by
    have H := condExp_mul_of_stronglyMeasurable_left (ma n) ((ml n).integrable_mul (el n))
      ((el n).integrable (by norm_num))
    rw [← integral_condExp (F.le n)]
    apply Eq.trans (integral_congr_ae H)
    have z : M n * μ[e n | F n] =ᵐ[μ] (0 : Ω → ℝ) := by
      filter_upwards [hc n] with w hw
      simp [hw]
    exact (integral_congr_ae z).trans (by simp)
  let a := fun n => ∫ w, e n w ^ 2 ∂μ
  have ms (n : ℕ) : (∫ w, M n w ^ 2 ∂μ) = ∑ i ∈ range n, a i := by
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have eq : (fun w => M (n+1) w ^ 2) =
          fun w => (M n w ^ 2 + 2 * (M n * e n) w) + e n w ^ 2 := by
        funext w; rw [stepM]; simp only [Pi.add_apply,Pi.mul_apply]; ring
      have hmul := ((ml n).integrable_mul (el n)).const_mul (2:ℝ)
      have hsum := integral_add ((ml n).integrable_sq.add hmul) (hi n)
      simp only [Pi.add_apply] at hsum
      rw [eq,hsum,integral_add (ml n).integrable_sq hmul,integral_const_mul,ort,ih,sum_range_succ]
      simp [a]
  let R : ℝ≥0 := (1 + ∑' i, a i).toNNReal
  have bound (n : ℕ) : eLpNorm (M n) 1 μ ≤ (R : ℝ≥0∞) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (mi n)]
    have l : (∫ w, ‖M n w‖ ∂μ) ≤ ∫ w, 1 + M n w ^ 2 ∂μ := by
      apply integral_mono (mi n).norm ((integrable_const _).add (ml n).integrable_sq)
      intro w
      simp only [Real.norm_eq_abs,Pi.add_apply]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (M n w + 1)],by nlinarith [sq_nonneg (M n w - 1)]⟩
    rw [integral_add (integrable_const _) (ml n).integrable_sq, integral_const,ms] at l
    have b : ∑ i ∈ range n, a i ≤ ∑' i, a i :=
      Summable.sum_le_tsum (range n) (fun i _ => integral_nonneg fun w => sq_nonneg _) hs
    change ENNReal.ofReal _ ≤ ENNReal.ofReal (1 + ∑' i, a i)
    exact ENNReal.ofReal_le_ofReal (l.trans (by simpa using add_le_add_right b (1:ℝ)))
  exact mart.submartingale.exists_ae_tendsto_of_bdd bound
end CMVW
