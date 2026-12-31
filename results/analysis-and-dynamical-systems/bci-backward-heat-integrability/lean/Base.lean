import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
def N (n : ℕ) : ℝ := (n : ℝ) + 1
def A (n : ℕ) : ℝ := Real.exp (-N n)
def w (n : ℕ) : ℝ := N n ^ 2
def R (β b : ℝ) (n : ℕ) : ℝ := Real.exp (β * w n ^ 2 + b * w n)
def q (r t : ℝ) : ℝ := 1 + 4*t/r^2
def packet (a r ω c : ℝ) (x : ℝ) : ℝ :=
  a * Real.exp (-(x-c)^2/r^2) * Real.cos (ω*(x-c))
def evolved (a r ω c t : ℝ) (x : ℝ) : ℝ :=
  a / Real.sqrt (q r t) * Real.exp (-t*ω^2/q r t - (x-c)^2/(r^2*q r t)) *
    Real.cos (ω*(x-c)/q r t)
def heat (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-(x-y)^2/(4*t)) * f y
def SmoothZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ m : ℕ, Tendsto (iteratedFDeriv ℝ m f) (cocompact E) (𝓝 0)
def LP (p : ℝ) (f : ℝ → ℝ) : Prop := MemLp f (ENNReal.ofReal p) volume
theorem N_one (n : ℕ) : 1 ≤ N n := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
theorem N_pos (n : ℕ) : 0 < N n := lt_of_lt_of_le zero_lt_one (N_one n)
theorem w_one (n : ℕ) : 1 ≤ w n := by
  unfold w
  nlinarith only [N_one n, sq_nonneg (N n - 1)]
theorem w_pos (n : ℕ) : 0 < w n := lt_of_lt_of_le zero_lt_one (w_one n)
theorem A_pos (n : ℕ) : 0 < A n := Real.exp_pos _
theorem A_le (n : ℕ) : A n ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [N_pos n])
theorem R_pos (β b : ℝ) (n : ℕ) : 0 < R β b n := Real.exp_pos _
theorem R_one {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (n : ℕ) : 1 ≤ R β b n :=
  Real.one_le_exp_iff.mpr (by unfold w; positivity)
theorem q_one {r t : ℝ} (ht : 0 ≤ t) : 1 ≤ q r t := by unfold q; linarith [show 0 ≤ 4*t/r^2 by positivity]
theorem q_pos {r t : ℝ} (ht : 0 ≤ t) : 0 < q r t := lt_of_lt_of_le zero_lt_one (q_one ht)
theorem A_sum : Summable A := by
  unfold A N
  simp_rw [neg_add, Real.exp_add, mul_comm (Real.exp (-_ : ℝ)) (Real.exp (-1))]
  exact Real.summable_exp_neg_nat.mul_left _
theorem packet_abs {a r ω c x : ℝ} (ha : 0 ≤ a) : |packet a r ω c x| ≤ a := by
  unfold packet
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ a * Real.exp (-(x-c)^2/r^2) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ ≤ a := by
      rw [mul_one]
      exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (x-c))) (sq_nonneg r)))
end
end BCI
