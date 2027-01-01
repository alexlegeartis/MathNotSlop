import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace Lauritzen

def moment (p:ℕ) (q:ℝ) (h n:ℕ) : ℝ := ∑ i∈Ico h n, ((i+1:ℕ):ℝ)^p*q^(i+1)
def sigma (q:ℝ) (h n:ℕ) : ℝ := Real.sqrt (moment 2 q h n)
def phaseLoss (q:ℝ) (h n:ℕ) (u:ℝ) : ℝ := ∑ i∈Ico h n, q^(i+1)*(1-Real.cos (((i+1:ℕ):ℝ)*u))

lemma moment_nonneg (p:ℕ) {q:ℝ} (hq:0≤q) (h n:ℕ) : 0≤moment p q h n := sum_nonneg fun i _=>by positivity
lemma moment_pos (p:ℕ) {q:ℝ} (hq:0<q) {h n:ℕ} (hn:h<n) : 0<moment p q h n := by
  have hm : h∈Ico h n := mem_Ico.mpr ⟨le_rfl,hn⟩
  exact (by positivity : 0<((h+1:ℕ):ℝ)^p*q^(h+1)).trans_le (single_le_sum (f:=fun i:ℕ=>((i+1:ℕ):ℝ)^p*q^(i+1)) (fun i _=>by positivity) hm)
lemma sigma_pos {q:ℝ} (hq:0<q) {h n:ℕ} (hn:h<n) : 0<sigma q h n := Real.sqrt_pos.mpr (moment_pos 2 hq hn)
lemma sigma_sq {q:ℝ} (hq:0≤q) (h n:ℕ) : sigma q h n ^2=moment 2 q h n := Real.sq_sqrt (moment_nonneg 2 hq h n)
lemma moment_split (p:ℕ) (q:ℝ) {h n:ℕ} (hn:h≤n) : moment p q 0 h + moment p q h n = moment p q 0 n := by
  unfold moment
  exact sum_Ico_consecutive _ (Nat.zero_le h) hn
lemma third_le_n_var {q:ℝ} (hq:0≤q) (h n:ℕ) : moment 3 q h n≤(n:ℝ)*moment 2 q h n := by
  unfold moment; rw [mul_sum]; apply sum_le_sum; intro i hi
  have hi' : (i+1:ℕ)≤n := by have H:=(mem_Ico.mp hi).2; omega
  have H : ((i+1:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast hi'
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right H (show 0≤(((i+1:ℕ):ℝ)^2)*q^(i+1) by positivity)]
lemma last_var_lower {q:ℝ} (hq:0≤q) {h n:ℕ} (hn:h<n) : (n:ℝ)^2*q^n≤moment 2 q h n := by
  have hm : n-1∈Ico h n:=mem_Ico.mpr ⟨by omega,by omega⟩
  have H := single_le_sum (f:=fun i:ℕ=>((i+1:ℕ):ℝ)^2*q^(i+1)) (fun i _=>by positivity) hm
  rw [show n-1+1=n by omega] at H; exact H

lemma phaseLoss_nonneg {q:ℝ} (hq:0≤q) (h n:ℕ) (u:ℝ) : 0≤phaseLoss q h n u := by
  unfold phaseLoss; exact sum_nonneg fun i _=>mul_nonneg (pow_nonneg hq _) (sub_nonneg.mpr (Real.cos_le_one _))

end Lauritzen
