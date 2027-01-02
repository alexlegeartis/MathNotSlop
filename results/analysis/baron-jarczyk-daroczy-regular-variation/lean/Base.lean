import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Set Filter Topology Finset
namespace Dar
noncomputable section
/-- The probability of the n-th possible next square-jump state. -/
def wt (x : ℝ) (n : ℕ) := x/(x+n)-x/(x+n+1)
def jump (x : ℝ) (n : ℕ) := (x+n)*(x+n+1)
def Equation (f : ℝ→ℝ) : Prop := ∀ x>0, f x=f (x+1)+f (x*(x+1))
def Positive (f : ℝ→ℝ) : Prop := ∀ x>0, 0<f x
def Bounded (f : ℝ→ℝ) (B : ℝ) : Prop := ∀ x>0, |f x|≤B
lemma wt_eq {x : ℝ} (hx : 0<x) (n : ℕ) : wt x n=x/jump x n := by
  have h1 : 0<x+n := by positivity
  have h2 : 0<x+n+1 := by positivity
  unfold wt jump
  field_simp
  <;> ring
lemma jump_pos {x : ℝ} (hx : 0<x) (n : ℕ) : 0<jump x n := by unfold jump; positivity
lemma jump_min {x : ℝ} (hx : 0<x) (n : ℕ) : x*(x+1)≤jump x n := by
  unfold jump
  have hn : (0:ℝ)≤n := by positivity
  nlinarith
lemma jump_square {x : ℝ} (hx : 0<x) (n : ℕ) : x^2≤jump x n := by
  linarith [jump_min hx n]
lemma wt_nonneg {x : ℝ} (hx : 0<x) (n : ℕ) : 0≤wt x n := by
  rw [wt_eq hx]
  exact (div_pos hx (jump_pos hx n)).le
lemma wt_sum {x : ℝ} (hx : 0<x) (N : ℕ) : ∑ n ∈ range N, wt x n = 1-x/(x+N) := by
  induction N with
  | zero => simp [hx.ne']
  | succ N ih =>
    rw [sum_range_succ,ih,wt,Nat.cast_succ]
    ring
lemma ratio_zero (x : ℝ) : Tendsto (fun n : ℕ=>x/(x+n)) atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ=>x+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp H).const_mul x
lemma wt_summable {x : ℝ} (hx : 0<x) : Summable (wt x) := by
  apply summable_of_sum_range_le (wt_nonneg hx)
  intro N; rw [wt_sum hx]
  exact sub_le_self _ (by positivity)
lemma wt_tsum {x : ℝ} (hx : 0<x) : ∑' n,wt x n=1 := by
  have H := (wt_summable hx).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique H
  simp_rw [wt_sum hx]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (ratio_zero x)
lemma wt_cont (n : ℕ) : ContinuousOn (fun x : ℝ => wt x n) (Ioi 0) := by
  unfold wt
  apply (continuous_id.continuousOn.div _ _).sub (continuous_id.continuousOn.div _ _)
  · fun_prop
  · intro x hx; exact (show 0<x+n by exact add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)).ne'
  · fun_prop
  · intro x hx; exact (show 0<x+n+1 by linarith [show (0:ℝ)≤n by positivity,show 0<x from hx]).ne'
lemma jump_cont (n : ℕ) : Continuous (fun x : ℝ => jump x n) := by unfold jump; fun_prop
lemma jump_log {x : ℝ} (hx : 1<x) (n : ℕ) :
    2*Real.log x≤Real.log (jump x n) := by
  have E : Real.log (x^2)=2*Real.log x := by rw [Real.log_pow]; norm_num
  rw [←E]
  exact Real.log_le_log (by positivity) (jump_square (lt_trans zero_lt_one hx) n)
end
end Dar
