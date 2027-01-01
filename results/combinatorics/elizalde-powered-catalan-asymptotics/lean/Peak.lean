import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Topology Set Real
namespace TouchPeak
noncomputable section
def F (x : ℝ) := x*(log x-1)
lemma expand {x y : ℝ} (hx : exp 1 ≤ x) (hxy : x ≤ y) :
    y-x ≤ F y - F x := by
  have hp := (exp_pos 1).trans_le hx
  have hq := hp.trans_le hxy
  have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq)) hq.le
  rw [log_div hp.ne' hq.ne',mul_sub y (x/y) 1,mul_div_cancel₀ _ hq.ne'] at H
  have E := log_le_log (exp_pos 1) hx
  rw [log_exp] at E
  unfold F
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr E)]
lemma monoF : StrictMonoOn F (Ici (exp 1)) := by
  intro x hx y _ hxy
  exact sub_pos.mp ((sub_pos.mpr hxy).trans_le (expand hx hxy.le))
lemma exists_peak (n : ℕ) : ∃ x : ℝ, exp 1 ≤ x ∧ F x = n := by
  let y := exp 1 + (n:ℝ)
  have hy : exp 1 ≤ y := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he : F (exp 1) = 0 := by simp [F]
  have H : ContinuousOn F (Icc (exp 1) y) := by
    exact continuousOn_id.mul ((continuousOn_id.log (fun x hx =>
      ((exp_pos 1).trans_le hx.1).ne')).sub continuousOn_const)
  have h1 : F (exp 1) ≤ n := by rw [he]; positivity
  have h2 := expand le_rfl hy
  rw [he] at h2
  obtain ⟨x,hx,hf⟩ := intermediate_value_Icc hy H
    (show (n:ℝ) ∈ Icc (F (exp 1)) (F y) from ⟨h1,by unfold y at *; linarith⟩)
  exact ⟨x,hx.1,hf⟩

def h (n : ℕ) := (exists_peak n).choose
lemma lower (n : ℕ) : exp 1 ≤ h n := (exists_peak n).choose_spec.1
lemma pos (n : ℕ) : 0 < h n := (exp_pos 1).trans_le (lower n)
lemma eqn (n : ℕ) : h n * (log (h n)-1) = n := (exists_peak n).choose_spec.2
lemma eqF (n : ℕ) : F (h n) = n := eqn n
lemma hmono : StrictMono h := by
  intro m n hm
  by_contra! hh
  have H := monoF.monotoneOn (lower n) (lower m) hh
  rw [eqF,eqF] at H
  exact (not_le_of_gt (Nat.cast_lt.mpr hm)) H
lemma increment (n : ℕ) : h (n+1) ≤ h n+1 := by
  have H := expand (lower n) (hmono.monotone (Nat.le_succ n))
  rw [eqF,eqF,Nat.cast_succ] at H
  linarith
lemma diverge : Tendsto h atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (F x))] with n hn
  by_contra! hnx
  have H := monoF (lower n) ((lower n).trans hnx.le) hnx
  rw [eqF] at H
  exact (not_lt_of_ge hn.le) H

def phi (n : ℕ) (x : ℝ) := n*log x-x*log x+2*x
lemma maximum (n : ℕ) {x : ℝ} (hx : 0 < x) : phi n x ≤ phi n (h n) := by
  have hp := pos n
  have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hp)) (Nat.cast_nonneg n)
  rw [log_div hx.ne' hp.ne'] at H
  have E : (n:ℝ)*(x/h n - 1) = (log (h n)-1)*(x-h n) := by
    rw [← eqn n]; field_simp
  rw [E] at H
  have L := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hx)) hx.le
  rw [log_div hp.ne' hx.ne',mul_sub x (h n/x) 1,mul_div_cancel₀ _ hx.ne'] at L
  unfold phi
  linarith
lemma envelope (n : ℕ) :
    log (h n) ≤ phi (n+1) (h (n+1)) - phi n (h n) ∧
    phi (n+1) (h (n+1)) - phi n (h n) ≤ log (h (n+1)) := by
  have H := maximum (n+1) (pos n)
  have L := maximum n (pos (n+1))
  unfold phi at *
  simp only [Nat.cast_succ] at *
  constructor <;> linarith

lemma sqrt_sandwich {x : ℝ} (hx : 0 < x) :
    (3-x)/2 ≤ 1/√x ∧ 1/√x ≤ (1+1/x)/2 := by
  have hp := Real.sqrt_pos.mpr hx
  have H := Real.sq_sqrt hx.le
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg (√x-1)) (show 0 ≤ √x+2 by linarith),
      congrArg (fun z : ℝ => z * √x) H]
  · have E : 1/√x = √x/x := by
      rw [div_eq_div_iff hp.ne' hx.ne']
      nlinarith
    rw [E]
    field_simp
    <;> nlinarith [sq_nonneg (√x-1)]
end
end TouchPeak
