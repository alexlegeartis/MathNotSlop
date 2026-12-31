import Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
open scoped BigOperators Real InnerProductSpace ENNReal NNReal Topology
open Set Function MeasureTheory Filter Bornology
namespace Bacher
noncomputable section
abbrev Sph (m : ℕ) := Metric.sphere (0:Space m) 1

theorem sph_norm {m : ℕ} (u : Sph m) : ‖(u:Space m)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using u.property

theorem sph_ne_zero {m : ℕ} (u : Sph m) : (u:Space m)≠0 := by intro h; have H:=sph_norm u; rw [h,norm_zero] at H; norm_num at H

def radValue {m : ℕ} (x : Space m) : Space m := if x=0 then plane 1 else ‖x‖⁻¹•x

theorem radValue_norm {m : ℕ} (x : Space m) : ‖radValue x‖=1 := by
  by_cases hx : x=0
  · simp [radValue,hx,plane_norm]
  · have hn := norm_pos_iff.mpr hx
    rw [radValue,if_neg hx,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']

def radMap {m : ℕ} (x : Space m) : Sph m := ⟨radValue x,by simpa [Metric.mem_sphere,dist_zero_right] using radValue_norm x⟩

theorem radMap_measurable (m : ℕ) : Measurable (radMap (m:=m)) := by
  apply Measurable.subtype_mk
  exact measurable_const.ite (measurableSet_singleton (0:Space m)) ((continuous_norm.measurable.inv).smul measurable_id)

def ballMeasure (m : ℕ) : Measure (Space m) := volume.restrict (Metric.ball 0 1)
def ballVolume (m : ℕ) : ℝ≥0∞ := volume (Metric.ball (0:Space m) 1)
/-- Normalized Euclidean surface measure on the actual unit sphere, in its
cone-measure (normalized radial pushforward of the unit ball) realization.
It is the normalized Hausdorff surface measure by polar coordinates. -/
def surface (m : ℕ) : Measure (Sph m) := (ballVolume m)⁻¹ • (ballMeasure m).map radMap

theorem ballVolume_pos (m : ℕ) : 0<ballVolume m :=
  Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self zero_lt_one⟩
theorem ballVolume_finite (m : ℕ) : ballVolume m≠∞ := Metric.isBounded_ball.measure_lt_top.ne

theorem surface_univ (m : ℕ) : surface m univ=1 := by
  rw [surface,Measure.smul_apply,Measure.map_apply (radMap_measurable m) MeasurableSet.univ,preimage_univ,
    ballMeasure,Measure.restrict_apply_univ,show volume (Metric.ball (0:Space m) 1)=ballVolume m from rfl,smul_eq_mul,ENNReal.inv_mul_cancel (ballVolume_pos m).ne' (ballVolume_finite m)]
instance (m : ℕ) : IsProbabilityMeasure (surface m) := ⟨surface_univ m⟩

/-- The restriction of an actual orthogonal transformation to the unit sphere. -/
def sphRotate {m : ℕ} (L : Space m≃ₗᵢ[ℝ]Space m) (x : Sph m) : Sph m :=
  ⟨L x,by simpa [Metric.mem_sphere,dist_zero_right,L.norm_map] using sph_norm x⟩
theorem sphRotate_measurable {m : ℕ} (L : Space m≃ₗᵢ[ℝ]Space m) : Measurable (sphRotate L) :=
  (L.continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem sphRotate_radMap {m : ℕ} (L : Space m≃ₗᵢ[ℝ]Space m) {x : Space m} (hx : x≠0) :
    sphRotate L (radMap x)=radMap (L x) := by
  have hLx : L x≠0 := fun h=>hx (L.injective (h.trans L.map_zero.symm))
  apply Subtype.ext
  change L (radValue x)=radValue (L x)
  rw [radValue,radValue,if_neg hx,if_neg hLx,L.norm_map,map_smul]

theorem ballMeasure_map {m : ℕ} (L : Space m≃ₗᵢ[ℝ]Space m) : (ballMeasure m).map L=ballMeasure m := by
  have hpre : L ⁻¹' Metric.ball (0:Space m) 1=Metric.ball 0 1 := by
    ext x; simp [Metric.mem_ball,dist_zero_right,L.norm_map]
  ext s hs
  rw [Measure.map_apply L.continuous.measurable hs,ballMeasure,Measure.restrict_apply (hs.preimage L.continuous.measurable),
    Measure.restrict_apply hs,← hpre,← preimage_inter]
  rw [hpre]
  exact L.measurePreserving.measure_preimage ((hs.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet)

/-- The normalized radial surface measure is invariant under every actual
orthogonal linear isometry. The origin exception in radial projection is
null, so does not compromise invariance. -/
theorem surface_rotate {m : ℕ} (L : Space m≃ₗᵢ[ℝ]Space m) : MeasurePreserving (sphRotate L) (surface m) (surface m) := by
  refine ⟨sphRotate_measurable L,?_⟩
  unfold surface
  rw [Measure.map_smul,Measure.map_map (sphRotate_measurable L) (radMap_measurable m)]
  have hnull : ∀ᵐ x ∂ballMeasure m,x≠0 := by
    have H : (ballMeasure m) ({0}:Set (Space m))=0 := by
      exact measure_mono_null (by rfl : ({0}:Set (Space m))⊆{0}) (by simp [ballMeasure])
    simpa using measure_eq_zero_iff_ae_notMem.mp H
  have he : sphRotate L ∘ (radMap (m:=m))=ᵐ[ballMeasure m] radMap ∘ L := hnull.mono (fun x hx=>sphRotate_radMap L hx)
  rw [Measure.map_congr he,← Measure.map_map (radMap_measurable m) L.continuous.measurable,ballMeasure_map L]
end
end Bacher
