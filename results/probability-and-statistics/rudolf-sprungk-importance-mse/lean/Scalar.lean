import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace RS

def sumN (n : ℕ) (u : ℕ→ℝ) : ℝ := ∑ i∈range n,u i
def avgN (n : ℕ) (u : ℕ→ℝ) : ℝ := sumN n u/n
def scN (n : ℕ) (u : ℕ→ℝ) : ℝ := sumN n u/Real.sqrt n
def estimate (n : ℕ) (W g : ℕ→ℝ) (fallback : ℝ) : ℝ :=
  if sumN n W=0 then fallback else sumN n (fun i=>W i*g i)/sumN n W

theorem sumN_succ (n : ℕ) (u : ℕ→ℝ) : sumN (n+1) u=sumN n u+u n := by simp [sumN,sum_range_succ]
theorem sumN_sub (n : ℕ) (u v : ℕ→ℝ) :
    sumN n (fun i=>u i-v i)=sumN n u-sumN n v := by simp [sumN,sum_sub_distrib]
theorem sumN_const (n : ℕ) (c : ℝ) : sumN n (fun _=>c)=n*c := by simp [sumN,nsmul_eq_mul]
theorem sumN_nonneg {n : ℕ} {u : ℕ→ℝ} (h : ∀ i<n,0≤u i) : 0≤sumN n u :=
  sum_nonneg fun i hi=>h i (mem_range.mp hi)

theorem weighted_sum_bounds (n : ℕ) {W g : ℕ→ℝ} {B : ℝ}
    (hW : ∀ i<n,0≤W i) (hg : ∀ i<n,|g i|≤B) :
    |sumN n (fun i=>W i*g i)|≤sumN n (fun i=>W i*|g i|) ∧
    sumN n (fun i=>W i*|g i|)≤B*sumN n W := by
  constructor
  · unfold sumN
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_nonneg (hW i (mem_range.mp hi))]
  · unfold sumN
    rw [mul_sum]
    exact sum_le_sum fun i hi=>by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hg i (mem_range.mp hi)) (hW i (mem_range.mp hi))

theorem estimate_bound (n : ℕ) {W g : ℕ→ℝ} {B fallback : ℝ}
    (hB : 0≤B) (hW : ∀ i<n,0≤W i) (hg : ∀ i<n,|g i|≤B) (hf : |fallback|≤B) :
    |estimate n W g fallback|≤B := by
  unfold estimate
  split
  · exact hf
  · rename_i h
    have hp : 0<sumN n W := lt_of_le_of_ne (sumN_nonneg hW) (Ne.symm h)
    rw [abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr ((weighted_sum_bounds n hW hg).1.trans (weighted_sum_bounds n hW hg).2)

theorem estimate_absWeighted (n : ℕ) {W g : ℕ→ℝ} {B fallback : ℝ}
    (hW : ∀ i<n,0≤W i) (hg : ∀ i<n,|g i|≤B) :
    sumN n (fun i=>W i*|g i|)*|estimate n W g fallback|≤B*|sumN n (fun i=>W i*g i)| := by
  have H := weighted_sum_bounds n hW hg
  by_cases h : sumN n W=0
  · have hZpos := sumN_nonneg (n:=n) (u:=fun i=>W i*|g i|) (fun i hi=>mul_nonneg (hW i hi) (abs_nonneg _))
    have hZ : sumN n (fun i=>W i*|g i|)=0 := by rw [h,mul_zero] at H; linarith [H.2]
    have hH : |sumN n (fun i=>W i*g i)|=0 := by rw [hZ] at H; exact le_antisymm H.1 (abs_nonneg _)
    rw [hZ,hH,mul_zero,zero_mul]
  · have hp : 0<sumN n W := lt_of_le_of_ne (sumN_nonneg hW) (Ne.symm h)
    simp only [estimate,if_neg h,abs_div,abs_of_pos hp]
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hp).2 (by nlinarith [mul_le_mul_of_nonneg_right H.2 (abs_nonneg (sumN n (fun i=>W i*g i)))])

theorem key_unnormalized (n : ℕ) {W g : ℕ→ℝ} {a B fallback : ℝ}
    (hB : 0≤B) (hW : ∀ i<n,0≤W i) (hg : ∀ i<n,|g i|≤B) (hf : |fallback|≤B) :
    (n:ℝ)*a*|estimate n W g fallback| ≤
      B*(|sumN n (fun i=>W i*g i)|+|sumN n (fun i=>W i*|g i|-a)|) := by
  have h₁ := estimate_absWeighted (fallback:=fallback) n hW hg
  have h₂ := estimate_bound n hB hW hg hf
  rw [sumN_sub,sumN_const]
  have h₃ : (n:ℝ)*a≤sumN n (fun i=>W i*|g i|)+|sumN n (fun i=>W i*|g i|)-(n:ℝ)*a| := by
    linarith [neg_abs_le (sumN n (fun i=>W i*|g i|)-(n:ℝ)*a)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)
    _ = _ := add_mul _ _ _
    _ ≤ _ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
    _ = _ := by ring

theorem key_scaled {n : ℕ} (hn : 0<n) {W g : ℕ→ℝ} {a B fallback : ℝ}
    (hB : 0≤B) (hW : ∀ i<n,0≤W i) (hg : ∀ i<n,|g i|≤B) (hf : |fallback|≤B) :
    a*|Real.sqrt n*estimate n W g fallback|≤
      B*(|scN n (fun i=>W i*g i)|+|scN n (fun i=>W i*|g i|-a)|) := by
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have he : (Real.sqrt (n:ℝ))^2=n := Real.sq_sqrt (by positivity)
  have H := key_unnormalized (a:=a) n hB hW hg hf
  rw [abs_mul,abs_of_pos hs]
  simp only [scN,abs_div,abs_of_pos hs,←add_div,←mul_div_assoc]
  apply (le_div_iff₀ hs).2
  calc
    a*(Real.sqrt (n:ℝ)*|estimate n W g fallback|)*Real.sqrt n
        = (Real.sqrt (n:ℝ))^2*a*|estimate n W g fallback| := by ring
    _ = (n:ℝ)*a*|estimate n W g fallback| := by rw [he]
    _ ≤ _ := H

theorem good_eq {n : ℕ} (hn : 0<n) (W g : ℕ→ℝ) (fallback : ℝ)
    (hW : 0<avgN n W) :
    Real.sqrt n*estimate n W g fallback = scN n (fun i=>W i*g i)/avgN n W := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn'
  have he : (Real.sqrt (n:ℝ))^2=n := Real.sq_sqrt hn'.le
  have h : sumN n W≠0 := by
    intro h; simp [avgN,h] at hW
  simp only [estimate,if_neg h,scN,avgN]
  field_simp [hs.ne',hn'.ne',h] <;> rw [he] <;> ring

-- On the good denominator event, its effect on the squared normalized sum is small.
theorem good_sq_bound {u h : ℝ} {ε : ℝ} (he : 0≤ε) (he' : ε≤1/2) (hu : |u-1|≤ε) :
    |(h/u)^2-h^2|≤10*ε*h^2 := by
  have H := abs_le.mp hu
  have hp : 0<u := by linarith
  have hm : 1/2≤u := by linarith
  have hM : u≤3/2 := by linarith
  have hsq : (1/4:ℝ)≤u^2 := by nlinarith
  have hu' : |1-u^2|≤(5/2)*ε := by
    rw [show 1-u^2=(1-u)*(1+u) by ring,abs_mul,abs_of_pos (by linarith : 0<1+u),abs_sub_comm]
    rw [mul_comm (5/2:ℝ) ε]
    exact mul_le_mul hu (show 1+u≤5/2 by linarith) (by linarith) he
  rw [show (h/u)^2-h^2=h^2*(1-u^2)/u^2 by field_simp [hp.ne'] <;> ring,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (sq_pos_of_pos hp)]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  calc
    _ ≤ h^2*((5/2)*ε) := mul_le_mul_of_nonneg_left hu' (sq_nonneg _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq (show 0≤10*ε*h^2 by positivity)]

end RS
