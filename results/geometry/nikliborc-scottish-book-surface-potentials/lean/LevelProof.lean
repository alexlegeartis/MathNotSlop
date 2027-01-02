import Level
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace NP
theorem convex_derivative_le {C : Set V} {F : V → ℝ} (hc : ConvexOn ℝ C F)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hd : DifferentiableAt ℝ F x) :
    fderiv ℝ F x (y-x) ≤ F y - F x := by
  let L : ℝ →ᵃ[ℝ] V := AffineMap.lineMap x y
  have hsub : Icc (0:ℝ) 1 ⊆ L ⁻¹' C := by
    intro t ht
    change AffineMap.lineMap x y t ∈ C
    rw [AffineMap.lineMap_apply_module]
    exact hc.1 hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hc' : ConvexOn ℝ (Icc (0:ℝ) 1) (F ∘ L) :=
    (hc.comp_affineMap L).subset hsub (convex_Icc _ _)
  have hL : HasDerivAt (fun t : ℝ => L t) (y-x) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).add_const x
    have hh' : HasDerivAt (fun t : ℝ => t • (y-x) + x) (y-x) 0 := by
      simpa only [one_smul] using hh
    exact hh' 
  have hL0 : L 0 = x := by simp [L]
  have hD := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hd.hasFDerivAt hL hL0.symm
  have h := hc'.le_slope_of_hasDerivAt (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) zero_lt_one hD
  simpa [slope_fun_def_field,L] using h

theorem regular_level : RegularLevelGeometry := by
  intro R m F hR hm hsm hstrong houter hmin
  let K := levelSet R F
  let T : Set V := {x | x ∈ ball (0:V) R ∧ F x < 1}
  have hKclosed : IsClosed K := isClosed_closedBall.inter
    (isClosed_Iic.preimage hsm.continuous)
  have hKcompact : IsCompact K :=
    (isCompact_closedBall (0:V) R).of_isClosed_subset hKclosed (fun _ hx => hx.1)
  have hTo : IsOpen T := isOpen_ball.inter (isOpen_Iio.preimage hsm.continuous)
  have hTsub : T ⊆ K := fun _ hx => ⟨ball_subset_closedBall hx.1,hx.2.le⟩
  have hTinter : T ⊆ interior K := interior_maximal hTsub hTo
  obtain ⟨y,hy,hFy⟩ := hmin
  have hyK : y ∈ K := hTsub ⟨hy,hFy⟩
  have hNonzero (x : V) (hx : x ∈ K) (hFx : F x = 1) : fderiv ℝ F x ≠ 0 := by
    have hc : ConvexOn ℝ (closedBall (0:V) R) F :=
      hstrong.convexOn (fun _ => by positivity)
    have h := convex_derivative_le hc hx.1 hyK.1 (hsm.differentiable (by simp) x)
    intro he
    rw [he,ContinuousLinearMap.zero_apply,hFx] at h
    linarith
  have hstrict : StrictConvex ℝ K := by
    intro x hx z hz hne a b ha hb hab
    apply hTinter
    have hx' : x ∈ ball (0:V) R := by simpa [dist_zero_right] using level_inside houter hx
    have hz' : z ∈ ball (0:V) R := by simpa [dist_zero_right] using level_inside houter hz
    refine ⟨(convex_ball _ _ ) hx' hz' ha.le hb.le hab,?_⟩
    have h := (hstrong.strictConvexOn hm).2 hx.1 hz.1 hne ha hb hab
    have hxF := hx.2
    have hzF := hz.2
    change F x ≤ 1 at hxF
    change F z ≤ 1 at hzF
    simp only [smul_eq_mul] at h
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxF),mul_nonneg hb.le (sub_nonneg.mpr hzF)]
  have hint : interior K = T := by
    apply Subset.antisymm ?_ hTinter
    intro x hx
    have hxK := interior_subset hx
    refine ⟨by simpa [dist_zero_right] using level_inside houter hxK,?_⟩
    have hle : F x ≤ 1 := hxK.2
    by_contra! hge
    have he := le_antisymm hle hge
    have hlocal : IsLocalMax F x := by
      filter_upwards [isOpen_interior.mem_nhds hx] with z hz
      have hh : F z ≤ 1 := (interior_subset hz : z ∈ K).2
      simpa only [he] using hh
    exact hNonzero x hxK he hlocal.fderiv_eq_zero
  have hfront : frontier K = {x | x ∈ ball (0:V) R ∧ F x = 1} := by
    rw [frontier,hKclosed.closure_eq,hint]
    ext x
    constructor
    · intro hx
      have hball : x ∈ ball (0:V) R := by simpa [dist_zero_right] using level_inside houter hx.1
      refine ⟨hball,le_antisymm hx.1.2 ?_⟩
      by_contra! hh
      exact hx.2 ⟨hball,hh⟩
    · rintro ⟨hb,he⟩
      exact ⟨⟨ball_subset_closedBall hb,he.le⟩,fun h => (ne_of_lt h.2) he⟩
  have hgood : GoodBody K := by
    refine ⟨hKcompact,⟨y,hTinter ⟨hy,hFy⟩⟩,hstrict,?_⟩
    intro x hx
    have hxK : x ∈ K := hKclosed.closure_eq ▸ hx.1
    rw [hfront] at hx
    refine ⟨ball 0 R,isOpen_ball,hx.1,fun v => F v - 1,
      (hsm.sub contDiff_const).contDiffOn,by linarith [hx.2],?_,⟨m,hm,?_⟩,?_⟩
    · rw [fderiv_sub_const]
      exact hNonzero x hxK hx.2
    · refine ⟨convex_ball _ _,?_⟩
      intro v hv w hw a b ha hb hab
      have hh := hstrong.2 (ball_subset_closedBall hv) (ball_subset_closedBall hw) ha hb hab
      simp only [smul_eq_mul] at hh ⊢
      linarith
    · ext v
      constructor
      · intro hv
        exact ⟨hv.2,sub_nonpos.mpr hv.1.2⟩
      · intro hv
        exact ⟨⟨ball_subset_closedBall hv.1,sub_nonpos.mp hv.2⟩,hv.1⟩
  exact ⟨hgood,hint,hfront⟩
end NP
