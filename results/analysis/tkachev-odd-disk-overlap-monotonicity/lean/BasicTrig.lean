import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
open Real Set
namespace TkScalar
noncomputable section
lemma increase {u t : ℝ} (h : u ≤ t) (f : ℝ → ℝ)
    (d : ∀ x ∈ Icc u t, ∃ y : ℝ, HasDerivAt f y x ∧ 0 ≤ y) : f u ≤ f t := by
  have m : MonotoneOn f (Icc u t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u t)
    · intro x hx
      obtain ⟨_,hd,_⟩ := d x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,hd,_⟩ := d x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,hd,p⟩ := d x (interior_subset hx)
      rwa [hd.deriv]
  exact m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
lemma cos_upper {t : ℝ} (ht : 0 ≤ t) : cos t ≤ 1-t^2/2+t^4/24 := by
  have h := increase ht (fun x => 1-x^2/2+x^4/24-cos x) (by
    intro x hx
    refine ⟨_,(((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add
      (((hasDerivAt_id' x).pow 4).div_const 24)).sub (hasDerivAt_cos x),?_⟩
    norm_num
    linarith [sin_ge_sub_cube hx.1])
  norm_num at h
  linarith
lemma sin_upper {t : ℝ} (ht : 0 ≤ t) : sin t ≤ t-t^3/6+t^5/120 := by
  have h := increase ht (fun x => x-x^3/6+x^5/120-sin x) (by
    intro x hx
    refine ⟨_,(((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add
      (((hasDerivAt_id' x).pow 5).div_const 120)).sub (hasDerivAt_sin x),?_⟩
    norm_num
    linarith [cos_upper hx.1])
  norm_num at h
  linarith
lemma gap {t : ℝ} (ht : 0 < t) (hu : t ≤ π/20) :
    0 ≤ sin t - t*cos t ∧ sin t - t*cos t ≤ t^3/3 := by
  have d (x : ℝ) : HasDerivAt (fun z => sin z - z*cos z) (x*sin x) x := by
    rw [show x*sin x = cos x - (1*cos x+x*(-sin x)) by ring]
    exact (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))
  have h := increase ht.le (fun x => sin x-x*cos x) (by
    intro x hx
    exact ⟨_,d x,mul_nonneg hx.1 (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos]))⟩)
  have g := increase ht.le (fun x => x^3/3-(sin x-x*cos x)) (by
    intro x hx
    refine ⟨_,(((hasDerivAt_id' x).pow 3).div_const 3).sub (d x),?_⟩
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le hx.1) hx.1])
  simp only [sin_zero,zero_mul,sub_zero,zero_pow (by decide : 3 ≠ 0),zero_div] at h g
  exact ⟨h,sub_nonneg.mp g⟩
end
end TkScalar
