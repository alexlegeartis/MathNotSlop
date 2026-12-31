import Variation
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace PrescribedRectangle
noncomputable section

theorem cov_derivatives {K : Set Plane} (hK : ConvexBody K) (hs : StrictConvex ℝ K)
    {r : ℝ} (hr : 0<r) (hg : 0<cov K (r,0)) :
    HasDerivAt (fun t=>cov K (r+t,0))
      (-(yhi (overlap K (r,0))-ylo (overlap K (r,0)))) 0 ∧
    HasDerivAt (fun t=>cov K (r,t))
      (right K (yhi (overlap K (r,0)))-right K (ylo (overlap K (r,0)))) 0 := by
  let C := overlap K (r,0)
  have hc : ConvexBody C := cov_pos_overlap_body hK hg
  let l := ylo C
  let u := yhi C
  let A := ylo K
  let B := yhi K
  have hlu : l<u := projection_lt hc
  have hl : A<l := (overlap_projection_inside hK hs hr (projection_ylo_mem hc)).1
  have hu : u<B := (overlap_projection_inside hK hs hr (projection_yhi_mem hc)).2
  let d := min (l-A) (B-u)/4
  have hd : 0<d := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hdl : 4*d≤l-A := by dsimp [d]; linarith [min_le_left (l-A) (B-u)]
  have hdu : 4*d≤B-u := by dsimp [d]; linarith [min_le_right (l-A) (B-u)]
  let J := Icc (A+2*d) (B-2*d)
  let J' := Icc (A+d) (B-d)
  let O := Ioo (A+2*d) (B-2*d)
  have hJ : IsCompact J := isCompact_Icc
  have hJ' : J⊆J' := by intro y hy; exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hP : Ioo l u⊆J := by intro y hy; exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hOJ : O⊆J := Ioo_subset_Icc_self
  have hproj (y : ℝ) (hy : y∈J') : y∈projection K := by
    rw [projection_eq hK]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hprojC : projection C⊆O := by
    rw [projection_eq hc]
    intro y hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hev := projection_eventually_inside hK.1 isOpen_Ioo hprojC
  obtain ⟨M,hM,hLip⟩ := chord_lipschitz hK hd
  let c : NNReal := ⟨M,hM⟩
  have hL : LipschitzOnWith c (left K) J' := LipschitzOnWith.of_dist_le_mul fun x hx y hy=>by
    simp only [Real.dist_eq]
    exact (hLip y hy x hx).1
  have hU : LipschitzOnWith c (right K) J' := LipschitzOnWith.of_dist_le_mul fun x hx y hy=>by
    simp only [Real.dist_eq]
    exact (hLip y hy x hx).2
  have hUcont : ContinuousOn (right K) J' := hU.continuousOn
  let f : ℝ→ℝ := fun y=>width K y-r
  have hfcont : ContinuousOn f J :=
    ((hU.continuousOn.mono hJ').sub (hL.continuousOn.mono hJ')).sub continuousOn_const
  have hactive : ∀ y∈J,(0<f y ↔ y∈Ioo l u) := by
    intro y hy
    have hyk := hproj y (hJ' hy)
    constructor
    · intro hyf
      have hyc := (overlap_level hK hr hyk).mpr (by unfold f at hyf; linarith)
      rw [projection_eq hc] at hyc
      refine ⟨lt_of_le_of_ne hyc.1 ?_,lt_of_le_of_ne hyc.2 ?_⟩
      · intro he
        have hwidth := overlap_width_exact hK hs hr hc (Or.inl he.symm)
        unfold f at hyf
        linarith
      · intro he
        have hwidth := overlap_width_exact hK hs hr hc (Or.inr he)
        unfold f at hyf
        linarith
    · intro hyi
      have h := overlap_width_gt hK hs hr hc hyi
      unfold f
      linarith
  have hzero : ∀ y∈J,y≠l→y≠u→f y≠0 := by
    intro y hy hyl hyu hz
    have hyk := hproj y (hJ' hy)
    have hyc := (overlap_level hK hr hyk).mpr (by unfold f at hz; linarith)
    rw [projection_eq hc] at hyc
    have hpos := (hactive y hy).mpr ⟨lt_of_le_of_ne hyc.1 hyl.symm,lt_of_le_of_ne hyc.2 hyu⟩
    linarith
  have hshift (y t : ℝ) (hy : y∈J) (ht : |t|<d) : y+t∈J' := by
    have h := abs_lt.mp ht
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  -- Radial variation: subtract the horizontal length increment from each active chord.
  let aRad : ℝ→ℝ→ℝ := fun t _=> -t
  have hRadPert : ∀ᶠ t in 𝓝 (0:ℝ),ContinuousOn (aRad t) J ∧ ∀ y∈J,|aRad t y|≤1*|t| :=
    Filter.Eventually.of_forall fun _=>⟨continuousOn_const,fun _ _=>by simp [aRad]⟩
  have hRadAct : HasDerivAt (fun t=>∫ y in Ioo l u,aRad t y) (-(u-l)) 0 := by
    have hEq : (fun t=>∫ y in Ioo l u,aRad t y)=(fun t=>-(u-l)*t) := by
      funext t
      simp only [aRad,setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le hlu.le]
      ring
    rw [hEq]
    exact hasDerivAt_const_mul _
  have hRad := clipped_integral_derivative hJ hP f aRad (by norm_num : 0≤(1:ℝ))
    hfcont hRadPert (fun _ _=>neg_zero) hactive hzero hRadAct
  have hRadEq : (fun t=>cov K (r+t,0)) =ᶠ[𝓝 (0:ℝ)] (fun t=>∫ y in J,pospart (f y+aRad t y)) := by
    have hm : ContinuousAt (fun t : ℝ=>((r+t,0) : Plane)) 0 := by fun_prop
    have hp : ∀ᶠ t in 𝓝 (0:ℝ),projection (overlap K (r+t,0))⊆O :=
      hm.tendsto.eventually (by simpa using hev)
    have hpos : ∀ᶠ t : ℝ in 𝓝 0,0≤r+t := by
      have hc : ContinuousAt (fun t : ℝ=>r+t) 0 := by fun_prop
      have he := hc.tendsto.eventually (Ioi_mem_nhds (show (0:ℝ)<r+0 by simpa using hr))
      exact he.mono fun _ ht=>le_of_lt ht
    filter_upwards [hp,hpos] with t ht htpos
    unfold cov
    rw [slice_formula_restrict (overlap_compact hK.1 _) hJ.measurableSet (ht.trans hOJ)]
    apply setIntegral_congr_fun hJ.measurableSet
    intro y hy
    change (volume : Measure ℝ).real (slice (overlap K (r+t,0)) y)=pospart (f y+aRad t y)
    rw [overlap_slice_radial_real hK htpos (hproj y (hJ' hy))]
    unfold pospart f aRad
    congr 1
    ring
  -- Vertical variation: clip the displaced right endpoint, and the active-region
  -- interval integral gives exactly the difference of the two right endpoints.
  let aVert : ℝ→ℝ→ℝ := fun t y=>right K (y+t)-right K y
  have hVertPert : ∀ᶠ t in 𝓝 (0:ℝ),ContinuousOn (aVert t) J ∧ ∀ y∈J,|aVert t y|≤M*|t| := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    have hcomp : ContinuousOn (fun y=>right K (y+t)) J :=
      hUcont.comp (continuous_id.add continuous_const).continuousOn (fun y hy=>hshift y t hy ht)
    refine ⟨hcomp.sub (hUcont.mono hJ'),?_⟩
    intro y hy
    have hh := (hLip y (hJ' hy) (y+t) (hshift y t hy ht)).2
    simpa [aVert] using hh
  have hVertAct : HasDerivAt (fun t=>∫ y in Ioo l u,aVert t y) (right K u-right K l) 0 :=
    shifted_interval_derivative (by linarith : A+d<l) (by linarith : u<B-d) hlu hUcont
  have hVert := clipped_integral_derivative hJ hP f aVert hM hfcont hVertPert
    (by intro y hy; simp [aVert]) hactive hzero hVertAct
  have hVertEq : (fun t=>cov K (r,t)) =ᶠ[𝓝 (0:ℝ)] (fun t=>∫ y in J,pospart (f y+aVert t y)) := by
    have hm : ContinuousAt (fun t : ℝ=>((r,t) : Plane)) 0 := by fun_prop
    have hp : ∀ᶠ t in 𝓝 (0:ℝ),projection (overlap K (r,t))⊆O :=
      hm.tendsto.eventually (by simpa using hev)
    have hsmall : ∀ᶠ t in 𝓝 (0:ℝ),M*|t|<r := by
      have hh : ContinuousAt (fun t : ℝ=>M*|t|) 0 := by fun_prop
      exact hh.tendsto.eventually (Iio_mem_nhds (by simpa using hr))
    filter_upwards [hp,Metric.ball_mem_nhds (0:ℝ) hd,hsmall] with t ht htd hsmall'
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at htd
    unfold cov
    rw [slice_formula_restrict (overlap_compact hK.1 _) hJ.measurableSet (ht.trans hOJ)]
    apply setIntegral_congr_fun hJ.measurableSet
    intro y hy
    obtain ⟨hl,hu⟩ := hLip y (hJ' hy) (y+t) (hshift y t hy htd)
    simp only [add_sub_cancel_left] at hl hu
    have hleft : left K (y+t)-r≤left K y := by
      linarith [(abs_le.mp hl).2]
    have hright : right K (y+t)-r≤right K y := by
      linarith [(abs_le.mp hu).2]
    change (volume : Measure ℝ).real (slice (overlap K (r,t)) y)=pospart (f y+aVert t y)
    rw [overlap_slice_vertical_real hK (hproj y (hJ' hy)) (hproj (y+t) (hshift y t hy htd)) hleft hright]
    rfl
  exact ⟨hRad.congr_of_eventuallyEq hRadEq,hVert.congr_of_eventuallyEq hVertEq⟩

#print axioms cov_derivatives
end
end PrescribedRectangle
