import Perspective
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual smooth odd homogeneous lift has uniformly small value and
ambient first and second derivatives on the unit sphere. The signed
perspective identities are proved in Perspective rather than assumed. -/
theorem homLift_bound {u : E} (hu : ‖u‖=1) {f : E→ℝ}
    (hf : ContDiff ℝ 2 f) (hzero : ∀ w, 1≤‖w‖ → f w=0)
    {ρ : ℝ} (hρ : 0≤ρ) (hj : ∀ w, JetBound f w ρ ρ ρ)
    (x : E) (hx : ‖x‖=1) :
    JetBound (homLift (innerSL ℝ u) u f) x ρ (4*ρ) (18*ρ) := by
  let L := innerSL ℝ u
  have hn : x≠0 := by intro h; rw [h,norm_zero] at hx; norm_num at hx
  by_cases h : L x=0
  · exact (zero_jet_of_eventual (homLift_zero_eventual L hu hzero hn h)).2.mono hρ (by positivity) (by positivity)
  have he := homLift_eq_eventual L u f x h
  by_cases hc : 1<‖chart L u x‖
  · have hh : ∀ᶠ y : E in 𝓝 x, 1<‖chart L u y‖ :=
      continuousAt_const.eventually_lt ((continuous_norm.continuousAt).comp (chart_cont L u x h)) hc
    have hz : rawLift L u f =ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [hh] with y hy
      simp [rawLift,hzero _ hy.le]
    exact (zero_jet_of_eventual (he.trans hz)).2.mono hρ (by positivity) (by positivity)
  have hc' : ‖chart L u x‖≤1 := le_of_not_gt hc
  let z := zmap L x
  have hz : ‖z‖≤2 := by
    have hz' : z=chart L u x+u := by change (L x)⁻¹ • x=((L x)⁻¹ • x-u)+u; rw [sub_add_cancel]
    rw [hz']
    exact (norm_add_le _ _).trans (by linarith)
  have hl : ‖L‖≤1 := by rw [show L=innerSL ℝ u by rfl,innerSL_apply_norm,hu]
  have hi : |L x|≤1 := by
    have hh := L.le_opNorm x
    rw [Real.norm_eq_abs,hx,mul_one] at hh
    exact hh.trans hl
  have hlo : 1/2≤|L x| := by
    have heq : x=L x • z := by dsimp [z,zmap]; rw [smul_smul,mul_inv_cancel₀ h,one_smul]
    have hnorm := congrArg norm heq
    rw [hx,norm_smul,Real.norm_eq_abs] at hnorm
    have hh := mul_le_mul_of_nonneg_left hz (abs_nonneg (L x))
    linarith
  have hv : rawLift L u f x=L x*f (z-u) := rfl
  have hg (v : E) : fderiv ℝ (rawLift L u f) x v =
      L v*f (z-u)+fderiv ℝ f (z-u) (v-L v • z) := raw_gradient hf L u x h v
  have hh (v w : E) : D2 (rawLift L u f) x v w =
      D2 f (z-u) (v-L v • z) (w-L w • z) / L x := raw_hessian hf L u x h v w
  have jb := chart_bounds (hj (z-u)) hl hz hlo hi hv hg hh
  have hd1 : fderiv ℝ (homLift L u f) x=fderiv ℝ (rawLift L u f) x := he.fderiv_eq
  have hd2 : D2 (homLift L u f) x=D2 (rawLift L u f) x := he.fderiv.fderiv_eq
  refine ⟨?_,?_,?_⟩
  · change |homLift L u f x|≤ρ; rw [he.eq_of_nhds]; exact jb.val
  · change ‖fderiv ℝ (homLift L u f) x‖≤4*ρ; rw [hd1]; exact jb.first
  · change ‖D2 (homLift L u f) x‖≤18*ρ; rw [hd2]; exact jb.second

end Baz
