import Transforms
open scoped BigOperators Real InnerProductSpace ENNReal NNReal Topology
open Set Function MeasureTheory Filter Bornology
namespace Bacher
noncomputable section

theorem one_local : LocallyBounded (fun _=>1) := fun _=>⟨1,fun _ _=>by simp⟩

theorem pattern_integral (m k : ℕ) (b c : Mask (k+1)) (ψ : ℝ→ℝ) (hm : Measurable ψ)
    (hp : LocallyBounded ψ) :
    (∫x : Sph m,ψ (radial (patternNormals m k b) x.1) ∂surface m)=
    (∫x : Sph m,ψ (radial (patternNormals m k c) x.1) ∂surface m) := by
  have H := pattern_bilinear m k (integralForm m) (fun i f g=>bbPair_rotate i f g) b c ψ (fun _=>1) hm measurable_const hp one_local
  change (∫x : Sph m,ψ (radial (patternNormals m k b) x.1)*1 ∂surface m)=
    (∫x : Sph m,ψ (radial (patternNormals m k c) x.1)*1 ∂surface m) at H
  simpa only [mul_one] using H

def radialDist (m k : ℕ) (b : Mask (k+1)) : Measure ℝ :=
  (surface m).map (fun x : Sph m=>radial (patternNormals m k b) x.1)

theorem radialDist_apply (m k : ℕ) (b : Mask (k+1)) {s : Set ℝ} (hs : MeasurableSet s) :
    radialDist m k b s=surface m ((fun x : Sph m=>radial (patternNormals m k b) x.1)⁻¹' s) :=
  Measure.map_apply (bb_measurable (patternRadialBB m k b)) hs

theorem radialDist_finite (m k : ℕ) (b : Mask (k+1)) (s : Set ℝ) :
    radialDist m k b s≠∞ := by
  have H : radialDist m k b univ=1 := by rw [radialDist_apply m k b MeasurableSet.univ,preimage_univ,surface_univ]
  exact ((measure_mono (subset_univ s)).trans_lt (by rw [H]; exact ENNReal.one_lt_top)).ne

theorem radialDist_test (m k : ℕ) (b : Mask (k+1)) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫x : Sph m,s.indicator (fun _=>1) (radial (patternNormals m k b) x.1) ∂surface m)=
    (radialDist m k b s).toReal := by
  rw [radialDist_apply m k b hs]
  have hpre : MeasurableSet ((fun x : Sph m=>radial (patternNormals m k b) x.1)⁻¹' s) :=
    hs.preimage (bb_measurable (patternRadialBB m k b))
  have he : (fun x : Sph m=>s.indicator (fun _=>(1:ℝ)) (radial (patternNormals m k b) x.1))=
      ((fun x : Sph m=>radial (patternNormals m k b) x.1)⁻¹' s).indicator (fun _=>1) := by
    funext x
    by_cases h : radial (patternNormals m k b) x.1∈s <;> simp [h]
  rw [he,integral_indicator hpre,integral_const]
  simp [measureReal_def]

/-- Equality of actual pushforward radial laws, not only of their moments. -/
theorem pattern_distribution (m k : ℕ) (b c : Mask (k+1)) : radialDist m k b=radialDist m k c := by
  ext s hs
  have hbound : LocallyBounded (s.indicator (fun _ : ℝ=>(1:ℝ))) :=
    globally_local ⟨1,fun r=>by by_cases h : r∈s <;> simp [h]⟩
  have H := pattern_integral m k b c (s.indicator (fun _=>1)) (measurable_const.indicator hs) hbound
  rw [radialDist_test m k b hs,radialDist_test m k c hs] at H
  exact ENNReal.toReal_eq_toReal_iff' (radialDist_finite m k b s) (radialDist_finite m k c s) |>.1 H
end
end Bacher
