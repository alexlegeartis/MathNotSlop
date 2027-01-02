import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PeakProb
open Real Filter Finset
namespace ER
lemma bw_sum {h : ℕ} (hh : 0 < h) : ∑ k ∈ range h, bw (h-1) k = 1 := by
  cases h with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one,bw,div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
    push_cast
    exact mul_inv_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)

open scoped Classical in
theorem bad_bin (hoeff : ∀ n : ℕ, 0 < n → ∀ u : ℝ, 0 < u →
    (∑ k ∈ (range (n+1)).filter (fun k : ℕ => u ≤ |2*(k:ℝ)-(n:ℝ)|), bw n k)
      ≤ 2*exp (-(u^2)/(2*n))) {e : ℝ} (he : 0 < e) {h : ℕ} (hh : 4 ≤ h) :
    (∑ k ∈ (range h).filter (fun k => ¬(central e h k ∧ central e h (h-1-k))), bw (h-1) k)
      ≤ 2*exp (-(1/8)*(h:ℝ)^(2*e)) := by
  let X := (h:ℝ)^(1/2+e)
  have hn : (4:ℝ) ≤ h := by exact_mod_cast hh
  have hp : 0 < (h:ℝ) := by linarith
  have hx : 2 ≤ X := by
    have h2 : 2 ≤ √(h:ℝ) := by nlinarith [sq_sqrt hp.le,sqrt_nonneg (h:ℝ)]
    rw [sqrt_eq_rpow] at h2
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (1:ℝ)/2 ≤ 1/2+e))
  have m : ((h-1:ℕ):ℝ) = h-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have b := hoeff (h-1) (by omega) (X/2) (by linarith)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h),m] at b
  refine le_trans ?_ (b.trans ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨hk',hb⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨hk',?_⟩
      have l := mem_range.mp hk'
      by_contra! hbad
      rw [abs_lt] at hbad
      apply hb
      unfold central
      rw [Nat.cast_sub (show k ≤ h-1 by omega),m,abs_le,abs_le]
      dsimp [X] at *
      constructor <;> constructor <;> linarith
    · intros; unfold bw; positivity
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2*((h:ℝ)-1))]
    have eq : X^2 = (h:ℝ)*(h:ℝ)^(2*e) := by
      unfold X
      rw [← Real.rpow_mul_natCast hp.le]
      push_cast
      rw [show ((1:ℝ)/2+e)*2 = 1+2*e by ring,Real.rpow_add hp,Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hp (2*e)]

theorem absorb_bin {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x * exp (-c*x^(2*e)) ≤ x^(-1/2+3*e) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop (by positivity : 0 < 2*e)).bound (show 0 < c/2 by positivity)] with x hx hl
  have hp : 0 < x := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (show 0 ≤ x^(2*e) by positivity)] at hl
  rw [Real.rpow_def_of_pos hp (-1/2+3*e)]
  calc
    _ = exp (log x + -c*x^(2*e)) := by rw [exp_add,exp_log hp]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [log_nonneg hx,mul_nonneg (log_nonneg hx) he.le])
end ER
