import JetRules
namespace Baz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Perspective transform z = x / L x, H = L x * f (z-u).
D H(v)=L(v)f+Df(v-L(v)z); D²H(v,w)=D²f(v-L(v)z,w-L(w)z)/L(x).
The terms involving Df cancel before taking norms. -/
lemma chart_bounds {f H : E → ℝ} {x u z : E} {L : E →L[ℝ] ℝ} {ρ : ℝ}
    (j : JetBound f (z-u) ρ ρ ρ) (hl : ‖L‖ ≤ 1) (hz : ‖z‖ ≤ 2)
    (lo : 1/2 ≤ |L x|) (hi : |L x| ≤ 1)
    (val : H x = L x * f (z-u))
    (grad : ∀ v, fderiv ℝ H x v = L v*f (z-u) + fderiv ℝ f (z-u) (v-L v • z))
    (hess : ∀ v w, D2 H x v w = D2 f (z-u) (v-L v • z) (w-L w • z) / L x) :
    JetBound H x ρ (4*ρ) (18*ρ) := by
  have hr := j.nonneg.1
  have ll (v : E) : ‖L v‖ ≤ ‖v‖ :=
    (L.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg v))
  have vv (v : E) : ‖v-L v • z‖ ≤ 3*‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    nlinarith [mul_le_mul (ll v) hz (norm_nonneg z) (norm_nonneg v)]
  have jf : ‖f (z-u)‖ ≤ ρ := by simpa [Real.norm_eq_abs] using j.val
  refine ⟨?_, ?_, ?_⟩
  · rw [val, abs_mul]
    exact (mul_le_mul hi j.val (abs_nonneg _) zero_le_one).trans (one_mul ρ).le
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [grad]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have a := mul_le_mul (ll v) jf (norm_nonneg _) (norm_nonneg v)
    have b := ((fderiv ℝ f (z-u)).le_opNorm (v-L v • z)).trans
      (mul_le_mul j.first (vv v) (norm_nonneg _) hr)
    linarith
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [hess, norm_div, Real.norm_eq_abs (L x)]
    apply (div_le_iff₀ (by linarith : 0 < |L x|)).mpr
    have b := ((D2 f (z-u)).le_opNorm (v-L v • z)).trans
      (mul_le_mul j.second (vv v) (norm_nonneg _) hr)
    refine ((D2 f (z-u) (v-L v • z)).le_opNorm (w-L w • z)).trans ?_
    refine (mul_le_mul b (vv w) (norm_nonneg _) (by positivity)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ 18*ρ*‖v‖*‖w‖ by positivity)]
end Baz
