import PatternBodies
import Surface
open scoped BigOperators Real InnerProductSpace ENNReal NNReal Topology
open Set Function MeasureTheory Filter Bornology
namespace Bacher
noncomputable section

def centroid {m : ℕ} (K : Set (Space m)) : Space m :=
  ((volume K).toReal)⁻¹ • ∫x in K,x

theorem patternBody_compact (m k : ℕ) (b : Mask (k+1)) : IsCompact (patternBody m k b) :=
  body_compact (N_gt_two k) (N_even _) _ _

theorem patternBody_neg_preimage (m k : ℕ) (b : Mask (k+1)) :
    (fun x : Space m=>-x) ⁻¹' patternBody m k b=patternBody m k b := by
  ext x
  constructor
  · intro hx
    simpa only [neg_neg] using pattern_symmetric m k b hx
  · exact pattern_symmetric m k b

theorem patternBody_neg_volume (m k : ℕ) (b : Mask (k+1)) :
    (volume.restrict (patternBody m k b)).map (fun x : Space m=>-x)=volume.restrict (patternBody m k b) := by
  let L : Space m≃ₗᵢ[ℝ]Space m := LinearIsometryEquiv.neg ℝ
  have he : (L : Space m→Space m) = (fun x=>-x) := rfl
  change (volume.restrict (patternBody m k b)).map (fun x : Space m=>-x)=_
  rw [←he]
  have hpre : L ⁻¹' patternBody m k b=patternBody m k b := patternBody_neg_preimage m k b
  ext s hs
  rw [Measure.map_apply L.continuous.measurable hs,Measure.restrict_apply (hs.preimage L.continuous.measurable),
      Measure.restrict_apply hs,←hpre,←preimage_inter,hpre]
  exact L.measurePreserving.measure_preimage ((hs.inter (patternBody_compact m k b).measurableSet).nullMeasurableSet)

theorem patternBody_integral_zero (m k : ℕ) (b : Mask (k+1)) :
    (∫x in patternBody m k b,x)=0 := by
  let μ : Measure (Space m) := volume.restrict (patternBody m k b)
  have H := integral_map (μ:=μ) measurable_neg.aemeasurable
    (continuous_id.aestronglyMeasurable : AEStronglyMeasurable id (μ.map (fun x : Space m=>-x)))
  change (∫x : Space m,id x ∂μ.map (fun x : Space m=>-x))=(∫x : Space m,-x ∂μ) at H
  have he : μ.map (fun x : Space m=>-x)=μ := patternBody_neg_volume m k b
  rw [he,integral_neg] at H
  change (∫x : Space m,x ∂μ)= -(∫x : Space m,x ∂μ) at H
  have HH : (2:ℝ)•(∫x : Space m,x ∂μ)=0 := by
    rw [two_smul]
    calc
      _ = (∫x : Space m,x ∂μ) + (-(∫x : Space m,x ∂μ)) := congrArg (fun y=> (∫x : Space m,x ∂μ)+y) H
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp HH).resolve_left (by norm_num)

theorem pattern_centroid_zero (m k : ℕ) (b : Mask (k+1)) : centroid (patternBody m k b)=0 := by
  simp [centroid,patternBody_integral_zero]
end
end Bacher
