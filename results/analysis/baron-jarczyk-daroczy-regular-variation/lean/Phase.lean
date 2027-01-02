import Kernel
import LogMoment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Filter Set Topology
namespace Dar
noncomputable section
/-- Clamping below 2 affects only an initial finite number of jumps. -/
def phase (x : ℝ) := Real.log (Real.log (max 2 x))/Real.log 2
def seed (ψ : ℝ→ℝ) (x : ℝ) := ψ (phase x)
lemma log_two_pos : 0<Real.log 2 := Real.log_pos (by norm_num)
lemma phase_eq {x : ℝ} (hx : 2≤x) : phase x=Real.log (Real.log x)/Real.log 2 := by simp [phase,max_eq_right hx]
lemma phase_cont : Continuous phase := by
  unfold phase
  have H : Continuous (fun x : ℝ=>max 2 x) := continuous_const.max continuous_id
  have H' := H.log (fun x=>ne_of_gt (show (0:ℝ)<max 2 x from (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)))
  exact (H'.log (fun x=>(Real.log_pos ((by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _))).ne')).div_const _
lemma seed_cont {ψ : ℝ→ℝ} (hc : Continuous ψ) : Continuous (seed ψ) := hc.comp phase_cont
lemma seed_bound {ψ : ℝ→ℝ} {B : ℝ} (hb : ∀ s,|ψ s|≤B) : Bounded (seed ψ) B :=
  fun x _=>hb (phase x)
lemma jump_two {x : ℝ} (hx : 2≤x) (n : ℕ) : 2≤jump x n := by
  have hp : 0<x := by linarith
  have H := jump_min hp n
  nlinarith
lemma log_jump_upper {x : ℝ} (hx : 0<x) (n : ℕ) :
    Real.log (jump x n)≤2*Real.log (x+n+1) := by
  rw [←show Real.log ((x+n+1)^2)=2*Real.log (x+n+1) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (jump_pos hx n)
  unfold jump
  have hz : 0<x+n+1 := by positivity
  nlinarith
lemma phase_gap {x : ℝ} (hx : 2≤x) (n : ℕ) :
    0≤phase (jump x n)-(phase x+1) ∧
    phase (jump x n)-(phase x+1)≤Real.log ((x+n+1)/x)/(Real.log x*Real.log 2) := by
  have hx0 : 0<x := by linarith
  have hlx : 0<Real.log x := Real.log_pos (by linarith)
  have hlj : 0<Real.log (jump x n) := Real.log_pos (by linarith [jump_two hx n])
  have H := jump_log (by linarith : 1<x) n
  have U := log_jump_upper hx0 n
  rw [phase_eq hx,phase_eq (jump_two hx n)]
  have he : Real.log (Real.log (jump x n))/Real.log 2-(Real.log (Real.log x)/Real.log 2+1)=
      Real.log (Real.log (jump x n)/(2*Real.log x))/Real.log 2 := by
    rw [Real.log_div hlj.ne' (mul_ne_zero (by norm_num) hlx.ne'),
      Real.log_mul (by norm_num) hlx.ne']
    field_simp [log_two_pos.ne']
    <;> ring
  rw [he]
  constructor
  · exact div_nonneg (Real.log_nonneg ((le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hlx)).mpr (by linarith))) log_two_pos.le
  · have H0 := Real.log_le_sub_one_of_pos (div_pos hlj (mul_pos (by norm_num : (0:ℝ)<2) hlx))
    have E : Real.log ((x+n+1)/x)=Real.log (x+n+1)-Real.log x := Real.log_div (by positivity) hx0.ne'
    rw [E]
    calc
      _ ≤ (Real.log (jump x n)/(2*Real.log x)-1)/Real.log 2 :=
        div_le_div_of_nonneg_right H0 log_two_pos.le
      _ ≤ (Real.log (x+n+1)-Real.log x)/(Real.log x*Real.log 2) := by
        apply (div_le_div_iff₀ log_two_pos (mul_pos hlx log_two_pos)).mpr
        have E : (Real.log (jump x n)/(2*Real.log x)-1)*(Real.log x*Real.log 2)=
            (Real.log (jump x n)/2-Real.log x)*Real.log 2 := by
          field_simp [hlx.ne'] <;> ring
        rw [E]
        exact mul_le_mul_of_nonneg_right (by linarith) log_two_pos.le
/-- Expected one-step defect of a Lipschitz periodic profile. -/
lemma seed_defect {ψ : ℝ→ℝ} {L : NNReal} {B : ℝ} (hp : Function.Periodic ψ 1)
    (hl : LipschitzWith L ψ) (hb : ∀ s,|ψ s|≤B) {x : ℝ} (hx : 2≤x) :
    |K (seed ψ) x-seed ψ x|≤(2*(L:ℝ)/Real.log 2)/Real.log x := by
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos (by linarith)
  let c := (L:ℝ)/(Real.log x*Real.log 2)
  have hc : 0≤c := div_nonneg (by positivity) (mul_pos hlog log_two_pos).le
  let d := fun y => seed ψ y-seed ψ x
  have hb' : Bounded (fun _=>seed ψ x) |seed ψ x| := fun _ _=>le_rfl
  have hd : ∀ n, |d (jump x n)|≤c*Real.log ((x+n+1)/x) := by
    intro n
    change |ψ (phase (jump x n))-ψ (phase x)|≤_
    rw [← hp (phase x)]
    have H := hl.dist_le_mul (phase (jump x n)) (phase x+1)
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (phase_gap hx n).1] at H
    exact H.trans (by
      have U := mul_le_mul_of_nonneg_left (phase_gap hx n).2 (show (0:ℝ)≤L by positivity)
      convert U using 1 <;> unfold c <;> ring)
  have hw := (wt_log hx0).1
  have H := ((hw.mul_left c).of_norm_bounded (f:=fun n=>wt x n*d (jump x n)) fun n=>by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wt_nonneg hx0 n)]
    exact (mul_le_mul_of_nonneg_left (hd n) (wt_nonneg hx0 n)).trans_eq (by ring)).hasSum
  have H' := H.norm_le_of_bounded (hw.hasSum.mul_left c) fun n=>by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wt_nonneg hx0 n)]
    exact (mul_le_mul_of_nonneg_left (hd n) (wt_nonneg hx0 n)).trans_eq (by ring)
  have h := mul_le_mul_of_nonneg_left (wt_log hx0).2 hc
  have H2 : c*(1+1/x)≤(2*(L:ℝ)/Real.log 2)/Real.log x := by
    have Hx : 1/x≤1 := (div_le_iff₀ hx0).mpr (by linarith)
    calc
      _ ≤ c*2 := mul_le_mul_of_nonneg_left (by linarith) hc
      _ = _ := by unfold c; ring
  have E := K_sub (seed_bound hb) hb' hx0
  rw [K_const _ hx0] at E
  rw [E]
  have HS : |K d x|≤c*(∑' n : ℕ,wt x n*Real.log ((x+n+1)/x)) := by simpa only [Real.norm_eq_abs,K] using H'
  exact HS.trans (h.trans H2)
end
end Dar
