import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
open Filter
open scoped ContDiff
namespace SchurSupport
theorem diagonal {f : ℕ → ℝ → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hb : ∀ n k : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ B) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Summable a ∧
      (∀ x, Summable fun n => a n * f n x) ∧
      ContDiff ℝ ∞ (fun x => ∑' n, a n * f n x) := by
  choose B hB using hb
  let M (n : ℕ) := 1 + ∑ k ∈ Finset.range (n+1), |B n k|
  have hm (n : ℕ) : 1 ≤ M n := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hp (n : ℕ) : 0 < M n := zero_lt_one.trans_le (hm n)
  let d (n : ℕ) := (1/2:ℝ)^n
  have hd : Summable d := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hd0 (n : ℕ) : 0 < d n := by unfold d; positivity
  let a (n : ℕ) := d n / M n
  have ha (n : ℕ) : 0 < a n := div_pos (hd0 n) (hp n)
  have bound (n k : ℕ) (h : k ≤ n) (x : ℝ) :
      ‖iteratedFDeriv ℝ k (a n • f n) x‖ ≤ d n := by
    have H : B n k ≤ M n := by
      refine (le_abs_self _).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
      exact Finset.single_le_sum (f := fun i => |B n i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [iteratedFDeriv_const_smul_apply, norm_smul, Real.norm_of_nonneg (ha n).le]
    · exact (mul_le_mul_of_nonneg_left ((hB n k x).trans H) (ha n).le).trans_eq
        (div_mul_cancel₀ _ (hp n).ne')
    · exact (hf n).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  refine ⟨a,ha, hd.of_nonneg_of_le (fun n => (ha n).le)
    (fun n => div_le_self (hd0 n).le (hm n)), ?_, ?_⟩
  · intro x
    exact hd.of_norm_bounded fun n => by
      simpa only [norm_iteratedFDeriv_zero,Pi.smul_apply,smul_eq_mul] using bound n 0 (Nat.zero_le n) x
  · change ContDiff ℝ ∞ (fun x => ∑' n, (a n • f n) x)
    refine contDiff_tsum_of_eventually (v := fun _ => d)
      (fun n => (hf n).const_smul (a n)) (fun _ _ => hd) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact eventually_atTop.2 ⟨k,fun n h => bound n k h⟩
end SchurSupport
