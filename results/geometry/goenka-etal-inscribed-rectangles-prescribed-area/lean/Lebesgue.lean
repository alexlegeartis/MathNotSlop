import Slices
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace PrescribedRectangle
noncomputable section

theorem cov_integral {K : Set Plane} (hK : ConvexBody K) (v : Plane) :
    cov K v=∫ x, ((fun p : Plane=>p+v) ⁻¹' K).indicator (1 : Plane→ℝ) x ∂volume.restrict K := by
  have hm : MeasurableSet ((fun p : Plane=>p+v) ⁻¹' K) :=
    (continuous_id.add continuous_const).measurable (body_meas hK)
  rw [integral_indicator_one hm,measureReal_restrict_apply hm]
  unfold cov area
  congr 1
  ext x
  simp [overlap,and_comm]

theorem continuous_cov {K : Set Plane} (hK : ConvexBody K) : Continuous (cov K) := by
  rw [continuous_iff_continuousAt]
  intro v
  let μ : Measure Plane := volume.restrict K
  letI : IsFiniteMeasure μ := ⟨by rw [show μ univ=volume K by simp [μ,body_meas hK]]; exact hK.1.measure_lt_top⟩
  let F : Plane→Plane→ℝ := fun w=>((fun p : Plane=>p+w) ⁻¹' K).indicator 1
  have hrepr (w : Plane) : cov K w=∫ x,F w x ∂μ := cov_integral hK w
  change Tendsto (cov K) (𝓝 v) (𝓝 (cov K v))
  rw [show cov K=(fun w=>∫ x,F w x ∂μ) from funext hrepr]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ : Plane=>1)
  · exact Filter.Eventually.of_forall (fun w=>((measurable_const.indicator
      ((continuous_id.add continuous_const).measurable (body_meas hK)) : Measurable (F w))).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall fun w=>Filter.Eventually.of_forall fun x=>?_
    by_cases h : x+w∈K <;> simp [F,Set.indicator,h]
  · exact integrable_const _
  · have hz : volume ((fun x : Plane=>x+v) ⁻¹' frontier K)=0 := by
      rw [measure_preimage_add_right, hK.2.1.addHaar_frontier (μ:=volume)]
    have hae : ∀ᵐ x ∂μ, x+v∉frontier K := ae_restrict_of_ae (ae_iff.mpr (by simp only [not_not]; change volume ((fun x : Plane=>x+v) ⁻¹' frontier K)=0; exact hz))
    filter_upwards [hae] with x hx
    by_cases hh : x+v∈K
    · have hInt : x+v∈interior K := by
        by_contra hn
        exact hx ⟨subset_closure hh,hn⟩
      have hev : ∀ᶠ w in 𝓝 v, x+w∈K :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp hInt)
      have he : ∀ᶠ w in 𝓝 v, F w x=F v x := by
        filter_upwards [hev] with w hw
        simp [F,Set.indicator,hw,hh]
      exact tendsto_const_nhds.congr' (he.mono fun _ h=>h.symm)
    · have hev : ∀ᶠ w in 𝓝 v, x+w∉K := by
        have hmem : x+v∈Kᶜ := hh
        exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          ((body_closed hK).isOpen_compl.mem_nhds hmem)
      have he : ∀ᶠ w in 𝓝 v, F w x=F v x := by
        filter_upwards [hev] with w hw
        simp [F,Set.indicator,hw,hh]
      exact tendsto_const_nhds.congr' (he.mono fun _ h=>h.symm)

theorem slice_formula {C : Set Plane} (hC : IsCompact C) :
    area C=∫ y : ℝ,(volume : Measure ℝ).real (slice C y) := by
  have hm : MeasurableSet C := hC.isClosed.measurableSet
  have h : Measurable (fun y : ℝ=>(volume : Measure ℝ) (slice C y)) :=
    measurable_measure_prodMk_right hm
  have hfin : ∀ᵐ y : ℝ, (volume : Measure ℝ) (slice C y)<∞ :=
    Filter.Eventually.of_forall fun y=>(slice_compact hC y).measure_lt_top
  unfold area Measure.real
  change (((volume : Measure ℝ).prod volume) C).toReal=_
  rw [Measure.prod_apply_symm hm]
  exact (integral_toReal h.aemeasurable hfin).symm

theorem slice_real_measurable {C : Set Plane} (hC : IsCompact C) :
    Measurable (fun y : ℝ=>(volume : Measure ℝ).real (slice C y)) := by
  unfold Measure.real
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hC.isClosed.measurableSet)

theorem slice_formula_restrict {C : Set Plane} (hC : IsCompact C) {J : Set ℝ} (hJ : MeasurableSet J)
    (hs : projection C⊆J) : area C=∫ y in J,(volume : Measure ℝ).real (slice C y) := by
  rw [slice_formula hC,←integral_indicator hJ]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y∈J
  · simp [Set.indicator_of_mem hy]
  · have he : slice C y=∅ := by
      by_contra hn
      have hne := Set.nonempty_iff_ne_empty.mpr hn
      exact hy (hs (slice_nonempty_iff.mp hne))
    simp [Set.indicator_of_notMem hy,he]

-- Compactness controls all perturbed overlap projections.
theorem projection_eventually_inside {K : Set Plane} (hK : IsCompact K) {v : Plane} {J : Set ℝ}
    (hJ : IsOpen J) (hv : projection (overlap K v)⊆J) :
    ∀ᶠ w in 𝓝 v,projection (overlap K w)⊆J := by
  let B : Set (Plane×Plane) := (K ×ˢ K) ∩ {pq | pq.1.2∉J}
  have hB : IsCompact B := (hK.prod hK).inter_right
    (by change IsClosed ((fun pq : Plane×Plane=>pq.1.2) ⁻¹' Jᶜ)
        exact hJ.isClosed_compl.preimage (continuous_snd.comp continuous_fst))
  let D : Set Plane := (fun pq : Plane×Plane=>pq.2-pq.1) '' B
  have hD : IsClosed D := (hB.image (continuous_snd.sub continuous_fst)).isClosed
  have hn : v∉D := by
    rintro ⟨⟨p,q⟩,hpq,he⟩
    change q-p=v at he
    have hq : p+v=q := by rw [←he]; abel
    exact hpq.2 (hv ⟨p,⟨hpq.1.1,hq ▸ hpq.1.2⟩,rfl⟩)
  have he : ∀ᶠ w in 𝓝 v,w∉D := hD.isOpen_compl.mem_nhds hn
  filter_upwards [he] with w hw
  rintro y ⟨p,hp,rfl⟩
  by_contra h
  apply hw
  exact ⟨(p,p+w),⟨⟨hp.1,hp.2⟩,h⟩,by simp⟩

theorem overlap_slice_general {K : Set Plane} (hK : ConvexBody K) {r t y : ℝ}
    (hy : y∈projection K) (hyt : y+t∈projection K) :
    slice (overlap K (r,t)) y=
      Icc (max (left K y) (left K (y+t)-r)) (min (right K y) (right K (y+t)-r)) := by
  ext x
  change ((x,y)∈K ∧ (x,y)+(r,t)∈K) ↔ _
  simp only [Prod.mk_add_mk]
  have hx : (x,y)∈K ↔ x∈Icc (left K y) (right K y) :=
    show x∈slice K y ↔ _ by rw [slice_eq hK hy]
  have hx' : (x+r,y+t)∈K ↔ x+r∈Icc (left K (y+t)) (right K (y+t)) :=
    show x+r∈slice K (y+t) ↔ _ by rw [slice_eq hK hyt]
  rw [hx,hx']
  simp only [mem_Icc,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩; exact ⟨⟨h1,by linarith⟩,⟨h2,by linarith⟩⟩
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩; exact ⟨⟨h1,h3⟩,⟨by linarith,by linarith⟩⟩

theorem overlap_slice_vertical_real {K : Set Plane} (hK : ConvexBody K) {r t y : ℝ}
    (hy : y∈projection K) (hyt : y+t∈projection K)
    (hl : left K (y+t)-r≤left K y) (hu : right K (y+t)-r≤right K y) :
    (volume : Measure ℝ).real (slice (overlap K (r,t)) y)=max (width K y-r+(right K (y+t)-right K y)) 0 := by
  rw [overlap_slice_general hK hy hyt,max_eq_left hl,min_eq_right hu,Real.volume_real_Icc]
  unfold width
  congr 1
  ring

theorem overlap_slice_radial_real {K : Set Plane} (hK : ConvexBody K) {r y : ℝ}
    (hr : 0≤r) (hy : y∈projection K) :
    (volume : Measure ℝ).real (slice (overlap K (r,0)) y)=max (width K y-r) 0 := by
  rw [overlap_slice hK hr hy,Real.volume_real_Icc]
  unfold width
  congr 1
  ring

#print axioms continuous_cov
#print axioms slice_formula
end
end PrescribedRectangle
