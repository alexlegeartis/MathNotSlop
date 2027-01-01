import Perimeter
open scoped ENNReal
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

lemma area_ae {E F : Set Point} (h : E=ᵐ[(volume : Measure Point)] F) : area E=area F := by
  unfold area Measure.real
  rw [measure_congr h]
lemma ePerim_ae {E F : Set Point} (h : E=ᵐ[(volume : Measure Point)] F) : ePerim E=ePerim F := by
  unfold ePerim
  congr 1
  funext f
  rw [setIntegral_congr_set h]
lemma perim_ae {E F : Set Point} (h : E=ᵐ[(volume : Measure Point)] F) : perimeter E=perimeter F := by unfold perimeter; rw [ePerim_ae h]
lemma ratio_ae {E F : Set Point} (p : ℝ) (h : E=ᵐ[(volume : Measure Point)] F) : ratio p E=ratio p F := by
  unfold ratio; rw [area_ae h,perim_ae h]
lemma energy_ae {E F : Set Point} (k : ℝ) (h : E=ᵐ[(volume : Measure Point)] F) : energy k E=energy k F := by
  unfold energy; rw [area_ae h,perim_ae h]

/-- Every admissible completed-measurable set has a Borel representative
    still physically inside U, with exactly the same area and perimeter. -/
lemma borel_rep {U E : Set Point} (hU : MeasurableSet U) (hE : Adm U E) :
    ∃ F, Adm U F ∧ MeasurableSet F ∧ F=ᵐ[(volume : Measure Point)] E := by
  let F := toMeasurable volume E ∩ U
  have hf : MeasurableSet F := (measurableSet_toMeasurable _ _).inter hU
  have hae : F=ᵐ[(volume : Measure Point)] E := by
    have H := hE.2.1.toMeasurable_ae_eq.inter (ae_eq_refl U)
    simpa [F,inter_eq_left.mpr hE.1] using H
  refine ⟨F,⟨inter_subset_right,hf.nullMeasurableSet,?_,?_⟩,hf,hae⟩
  · rw [area_ae hae]; exact hE.2.2.1
  · rw [ePerim_ae hae]; exact hE.2.2.2
lemma Cheeger_borel_rep {U E : Set Point} {p : ℝ} (hU : MeasurableSet U) (hE : Cheeger U p E) :
    ∃ F,Cheeger U p F ∧ MeasurableSet F ∧ area F=area E := by
  obtain ⟨F,hF,hmeas,hae⟩ := borel_rep hU hE.1
  refine ⟨F,⟨hF,?_⟩,hmeas,area_ae hae⟩
  intro G hG
  rw [ratio_ae p hae]
  exact hE.2 G hG

lemma MinF_borel_rep {U E : Set Point} {k : ℝ} (hU : MeasurableSet U) (hE : MinF U k E) :
    ∃ F,MinF U k F ∧ MeasurableSet F ∧ area F=area E := by
  obtain ⟨F,hF,hmeas,hae⟩ := borel_rep hU hE.1
  refine ⟨F,⟨hF,?_⟩,hmeas,area_ae hae⟩
  intro G hG
  rw [energy_ae k hae]; exact hE.2 G hG
end
end CS
