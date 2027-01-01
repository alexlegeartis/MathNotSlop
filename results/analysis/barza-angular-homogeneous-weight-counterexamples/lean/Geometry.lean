import Base
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

lemma volume_rect (a b c d:ℝ) :
    volume (Ioo a b ×ˢ Ioo c d : Set Point)=ENNReal.ofReal (b-a)*ENNReal.ofReal (d-c) := by
  change (volume : Measure ℝ).prod volume (Ioo a b ×ˢ Ioo c d)=_
  rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]

lemma domain_volume_finite {D:Set Point} (h:BoundedDomain D) : volume D≠∞ := by
  obtain ⟨R,hR,hsub⟩:=h.2.2.2.1
  apply ne_top_of_le_ne_top _ (measure_mono hsub)
  rw [volume_rect]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma shrink_measurable : Measurable shrink :=
  (measurable_fst.div_const 2).prodMk measurable_snd

/-- Actual planar Lebesgue pushforward by horizontal halving. -/
theorem shrink_map_volume : Measure.map shrink (volume:Measure Point)= (2:ℝ≥0∞) • (volume:Measure Point) := by
  have h: shrink = Prod.map (fun x:ℝ=>(1/2:ℝ)*x) id := by
    funext z; cases z with | mk x y => simp [shrink,Prod.map]; ring
  rw [h]
  change Measure.map (Prod.map (fun x:ℝ=>(1/2:ℝ)*x) id) ((volume:Measure ℝ).prod volume)=
    (2:ℝ≥0∞) • ((volume:Measure ℝ).prod volume)
  rw [←Measure.map_prod_map (volume:Measure ℝ) (volume:Measure ℝ) (show Measurable (fun x:ℝ=>(1/2:ℝ)*x) from measurable_const.mul measurable_id) (measurable_id : Measurable (id:ℝ→ℝ)),
    Measure.map_id,Real.map_volume_mul_left (by norm_num : (1/2:ℝ)≠0),Measure.prod_smul_left]
  norm_num

lemma shrink_preimage_volume {D:Set Point} (hD:MeasurableSet D) :
    volume (shrink ⁻¹' D)=2*volume D := by
  rw [←Measure.map_apply shrink_measurable hD,shrink_map_volume,Measure.smul_apply,smul_eq_mul]

lemma shrink_mem {D:Set Point} (hD:Down D) (hQ:D⊆Q) {z:Point} (hz:z∈D) : shrink z∈D := by
  have hx:0<z.1:=(hQ hz).1
  have hy:0<z.2:=(hQ hz).2
  exact hD z hz (shrink z) ⟨by change 0<z.1/2; linarith,hy⟩ (by dsimp [shrink]; linarith) le_rfl

lemma shrink_band {z:Point} (hz:z∈Band 1 2) : shrink z∈Band 2 4 := by
  have hQ:z∈Q:=hz.2.2
  have hx:0<z.1:=hQ.1
  have hy:0<z.2:=hQ.2
  refine ⟨?_,?_,⟨?_,hy⟩⟩
  · dsimp [shrink]; linarith [hz.1]
  · dsimp [shrink]; linarith [hz.2.1]
  · change 0<z.1/2; linarith

lemma band_area_bound {D:Set Point} (hD:MeasurableSet D) (hQ:D⊆Q) (hd:Down D) :
    volume (D∩Band 1 2)≤2*volume (D∩Band 2 4) := by
  rw [←shrink_preimage_volume (hD.inter (measurable_Band 2 4))]
  apply measure_mono
  intro z hz
  exact ⟨shrink_mem hd hQ hz.1,shrink_band hz.2⟩

lemma rect_in_down {D:Set Point} (hd:Down D) (hQ:D⊆Q) {z:Point} (hz:z∈D) :
    Ioo 0 z.1 ×ˢ Ioo 0 z.2 ⊆ D := by
  intro w hw
  exact hd z hz w ⟨hw.1.1,hw.2.1⟩ hw.1.2.le hw.2.2.le

lemma xy_le_area {D:Set Point} (hD:BoundedDomain D) {z:Point} (hz:z∈D) :
    z.1*z.2≤(volume D).toReal := by
  have h:=measure_mono (μ:=(volume:Measure Point)) (rect_in_down hD.2.2.1 hD.2.1 hz)
  rw [volume_rect,sub_zero,sub_zero,←ENNReal.ofReal_mul (hD.2.1 hz).1.le] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (domain_volume_finite hD)).mp h

lemma small_rect_in_band {D:Set Point} (hd:Down D) {z:Point} (hz:z∈D∩Band 1 2) :
    Ioo (z.1/5) (z.1/4) ×ˢ Ioo (z.1/2) (3*z.1/4) ⊆ D∩Band 2 4 := by
  have hx:0<z.1:=hz.2.2.2.1
  have hy: z.1<z.2 := by linarith [hz.2.1]
  intro w hw
  have hwx1:w.1>z.1/5:=hw.1.1
  have hwx2:w.1<z.1/4:=hw.1.2
  have hwy1:w.2>z.1/2:=hw.2.1
  have hwy2:w.2<3*z.1/4:=hw.2.2
  have hwQ:w∈Q:=by
    change 0<w.1 ∧ 0<w.2
    constructor <;> linarith
  refine ⟨hd z hz.1 w hwQ (by linarith) (by linarith),⟨by linarith,by linarith,hwQ⟩⟩

lemma band_volume_finite {D:Set Point} (hD:BoundedDomain D) (a b:ℝ) : volume (D∩Band a b)≠∞ :=
  ne_top_of_le_ne_top (domain_volume_finite hD) (measure_mono inter_subset_left)

lemma xy_le_band_area {D:Set Point} (hD:BoundedDomain D) {z:Point} (hz:z∈D∩Band 1 2) :
    z.1*z.2≤160*(volume (D∩Band 2 4)).toReal := by
  have hx:0<z.1:=hz.2.2.2.1
  have hy:z.2<2*z.1:=hz.2.2.1
  have H:=measure_mono (μ:=(volume:Measure Point)) (small_rect_in_band hD.2.2.1 hz)
  rw [volume_rect,←ENNReal.ofReal_mul (by linarith : 0≤z.1/4-z.1/5)] at H
  have he: (z.1/4-z.1/5)*(3*z.1/4-z.1/2)=z.1^2/80:=by ring
  rw [he] at H
  have HB := (ENNReal.ofReal_le_iff_le_toReal (band_volume_finite hD 2 4)).mp H
  have hh:=mul_le_mul_of_nonneg_left hy.le hx.le
  nlinarith

lemma mass_mono_set (w:Point→ℝ) {D E:Set Point} (h:D⊆E) : mass w D≤mass w E :=
  lintegral_mono_set h
lemma mass_const (c:ℝ) (D:Set Point) : mass (fun _=>c) D=ENNReal.ofReal c*volume D :=
  setLIntegral_const _ _
lemma mass_le_const {w:Point→ℝ} {D:Set Point} (hD:MeasurableSet D) {c:ℝ}
    (h:∀ z∈D,w z≤c) : mass w D≤ENNReal.ofReal c*volume D := by
  rw [←mass_const]
  exact setLIntegral_mono' hD (fun z hz=>ENNReal.ofReal_le_ofReal (h z hz))
lemma mass_ge_const {w:Point→ℝ} {D:Set Point} (hD:MeasurableSet D) {c:ℝ}
    (h:∀ z∈D,c≤w z) : ENNReal.ofReal c*volume D≤mass w D := by
  rw [←mass_const]
  exact setLIntegral_mono' hD (fun z hz=>ENNReal.ofReal_le_ofReal (h z hz))

/-- Pushforward and downward inclusion, giving the exact degree-zero
mass comparison for any positive angular profile. -/
theorem phi_mass_comparison {φ:ℝ→ℝ} (hφ:Measurable φ) {D:Set Point}
    (hD:MeasurableSet D) (hQ:D⊆Q) (hd:Down D) : mass (uPhi φ) D≤2*mass (vPhi φ) D := by
  unfold mass
  have hsub:D⊆shrink ⁻¹' D:=fun z hz=>shrink_mem hd hQ hz
  have eq:∀ z,uPhi φ z=vPhi φ (shrink z):=by intro z; unfold vPhi shrink; congr 1; ext <;> simp <;> ring
  calc
    _ = ∫⁻ z in D,ENNReal.ofReal (vPhi φ (shrink z)) := by simp_rw [eq]
    _ ≤ ∫⁻ z in shrink ⁻¹' D,ENNReal.ofReal (vPhi φ (shrink z)) := lintegral_mono_set hsub
    _ = ∫⁻ z, D.indicator (fun z=>ENNReal.ofReal (vPhi φ z)) (shrink z) := by
      rw [←lintegral_indicator (shrink_measurable hD)]
      apply lintegral_congr
      intro z
      by_cases hz:shrink z∈D <;> simp [hz]
    _ = ∫⁻ z, D.indicator (fun z=>ENNReal.ofReal (vPhi φ z)) z ∂Measure.map shrink volume := by
      rw [lintegral_map ((measurable_vPhi hφ).ennreal_ofReal.indicator hD) shrink_measurable]
    _ = 2*∫⁻ z in D, ENNReal.ofReal (vPhi φ z) := by
      rw [shrink_map_volume,lintegral_smul_measure,lintegral_indicator hD,smul_eq_mul]

end
end Barza
