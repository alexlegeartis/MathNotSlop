import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset Set
namespace ASR

noncomputable def poly (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range 25, ((k.factorial : ℝ)⁻¹ * t^k) * iteratedDeriv k f 0

theorem poly_rem (f : ℝ → ℝ) (hc : ContDiff ℝ 25 f)
    (hb : ∀ t, |iteratedDeriv 25 f t| ≤ 1) (t : ℝ) (ht : |t| ≤ 3) :
    |f t - poly f t| ≤ (1:ℝ)/10^12 := by
  by_cases e : t=0
  · subst t
    simp [poly,sum_range_succ]
  obtain ⟨u,hu,hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f:=f) (n:=24) (x₀:=0) (x:=t) (Ne.symm e) hc.contDiffOn
  have hp : taylorWithinEval f 24 (uIcc 0 t) 0 t = poly f t := by
    rw [taylor_within_apply,poly]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ 25 := by have := mem_range.mp hk; omega
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm e))
      (hc.of_le (by exact_mod_cast hk')).contDiffAt left_mem_uIcc]
    simp
  rw [hp,sub_zero] at hr
  rw [hr,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((24+1:ℕ).factorial:ℝ))]
  calc
    _ ≤ (1:ℝ)*3^25 / ((25:ℕ).factorial:ℝ) := by gcongr; exact hb u
    _ ≤ _ := by norm_num [Nat.factorial]

private theorem sin0 : iteratedDeriv 0 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 0) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin1 : iteratedDeriv 1 Real.sin 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 0) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin2 : iteratedDeriv 2 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 1) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin3 : iteratedDeriv 3 Real.sin 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 1) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin4 : iteratedDeriv 4 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 2) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin5 : iteratedDeriv 5 Real.sin 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 2) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin6 : iteratedDeriv 6 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 3) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin7 : iteratedDeriv 7 Real.sin 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 3) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin8 : iteratedDeriv 8 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 4) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin9 : iteratedDeriv 9 Real.sin 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 4) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin10 : iteratedDeriv 10 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 5) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin11 : iteratedDeriv 11 Real.sin 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 5) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin12 : iteratedDeriv 12 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 6) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin13 : iteratedDeriv 13 Real.sin 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 6) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin14 : iteratedDeriv 14 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 7) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin15 : iteratedDeriv 15 Real.sin 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 7) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin16 : iteratedDeriv 16 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 8) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin17 : iteratedDeriv 17 Real.sin 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 8) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin18 : iteratedDeriv 18 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 9) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin19 : iteratedDeriv 19 Real.sin 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 9) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin20 : iteratedDeriv 20 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 10) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin21 : iteratedDeriv 21 Real.sin 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 10) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin22 : iteratedDeriv 22 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 11) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin23 : iteratedDeriv 23 Real.sin 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_odd_sin 11) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem sin24 : iteratedDeriv 24 Real.sin 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_even_sin 12) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
noncomputable def sinP (t : ℝ) : ℝ := (1:ℝ)*t^1/1 + (-1:ℝ)*t^3/6 + (1:ℝ)*t^5/120 + (-1:ℝ)*t^7/5040 + (1:ℝ)*t^9/362880 + (-1:ℝ)*t^11/39916800 + (1:ℝ)*t^13/6227020800 + (-1:ℝ)*t^15/1307674368000 + (1:ℝ)*t^17/355687428096000 + (-1:ℝ)*t^19/121645100408832000 + (1:ℝ)*t^21/51090942171709440000 + (-1:ℝ)*t^23/25852016738884976640000

theorem sin_poly (t : ℝ) : poly Real.sin t = sinP t := by
  simp only [poly,sinP,sum_range_succ,range_zero,sum_empty, sin0,sin1,sin2,sin3,sin4,sin5,sin6,sin7,sin8,sin9,sin10,sin11,sin12,sin13,sin14,sin15,sin16,sin17,sin18,sin19,sin20,sin21,sin22,sin23,sin24]
  norm_num [Nat.factorial]
  <;> ring

theorem sin_rem (t : ℝ) (ht : |t| ≤ 3) : |Real.sin t - sinP t| ≤ (1:ℝ)/10^12 := by
  rw [← sin_poly]
  exact poly_rem Real.sin Real.contDiff_sin (Real.abs_iteratedDeriv_sin_le_one 25) t ht

theorem sin_cert (t s : ℝ) (ht : |t| ≤ 3) (hp : |sinP t-s| ≤ (1:ℝ)/10^11) :
    |Real.sin t-s| ≤ (1:ℝ)/10^10 := by
  have h := abs_add_le (Real.sin t - sinP t) (sinP t - s)
  rw [show Real.sin t - sinP t + (sinP t-s) = Real.sin t-s by ring] at h
  linarith [sin_rem t ht]
private theorem cos0 : iteratedDeriv 0 Real.cos 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 0) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos1 : iteratedDeriv 1 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 0) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos2 : iteratedDeriv 2 Real.cos 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 1) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos3 : iteratedDeriv 3 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 1) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos4 : iteratedDeriv 4 Real.cos 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 2) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos5 : iteratedDeriv 5 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 2) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos6 : iteratedDeriv 6 Real.cos 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 3) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos7 : iteratedDeriv 7 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 3) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos8 : iteratedDeriv 8 Real.cos 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 4) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos9 : iteratedDeriv 9 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 4) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos10 : iteratedDeriv 10 Real.cos 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 5) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos11 : iteratedDeriv 11 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 5) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos12 : iteratedDeriv 12 Real.cos 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 6) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos13 : iteratedDeriv 13 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 6) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos14 : iteratedDeriv 14 Real.cos 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 7) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos15 : iteratedDeriv 15 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 7) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos16 : iteratedDeriv 16 Real.cos 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 8) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos17 : iteratedDeriv 17 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 8) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos18 : iteratedDeriv 18 Real.cos 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 9) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos19 : iteratedDeriv 19 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 9) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos20 : iteratedDeriv 20 Real.cos 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 10) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos21 : iteratedDeriv 21 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 10) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos22 : iteratedDeriv 22 Real.cos 0 = -1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 11) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos23 : iteratedDeriv 23 Real.cos 0 = 0 := by
  have h := congrFun (Real.iteratedDeriv_odd_cos 11) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
private theorem cos24 : iteratedDeriv 24 Real.cos 0 = 1 := by
  have h := congrFun (Real.iteratedDeriv_even_cos 12) (0:ℝ)
  norm_num at h ⊢
  all_goals exact h
noncomputable def cosP (t : ℝ) : ℝ := (1:ℝ)*t^0/1 + (-1:ℝ)*t^2/2 + (1:ℝ)*t^4/24 + (-1:ℝ)*t^6/720 + (1:ℝ)*t^8/40320 + (-1:ℝ)*t^10/3628800 + (1:ℝ)*t^12/479001600 + (-1:ℝ)*t^14/87178291200 + (1:ℝ)*t^16/20922789888000 + (-1:ℝ)*t^18/6402373705728000 + (1:ℝ)*t^20/2432902008176640000 + (-1:ℝ)*t^22/1124000727777607680000 + (1:ℝ)*t^24/620448401733239439360000

theorem cos_poly (t : ℝ) : poly Real.cos t = cosP t := by
  simp only [poly,cosP,sum_range_succ,range_zero,sum_empty, cos0,cos1,cos2,cos3,cos4,cos5,cos6,cos7,cos8,cos9,cos10,cos11,cos12,cos13,cos14,cos15,cos16,cos17,cos18,cos19,cos20,cos21,cos22,cos23,cos24]
  norm_num [Nat.factorial]
  <;> ring

theorem cos_rem (t : ℝ) (ht : |t| ≤ 3) : |Real.cos t - cosP t| ≤ (1:ℝ)/10^12 := by
  rw [← cos_poly]
  exact poly_rem Real.cos Real.contDiff_cos (Real.abs_iteratedDeriv_cos_le_one 25) t ht

theorem cos_cert (t s : ℝ) (ht : |t| ≤ 3) (hp : |cosP t-s| ≤ (1:ℝ)/10^11) :
    |Real.cos t-s| ≤ (1:ℝ)/10^10 := by
  have h := abs_add_le (Real.cos t - cosP t) (cosP t - s)
  rw [show Real.cos t - cosP t + (cosP t-s) = Real.cos t-s by ring] at h
  linarith [cos_rem t ht]
end ASR
