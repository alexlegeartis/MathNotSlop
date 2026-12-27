import Triangle
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Soifer
scoped instance : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
  rw [Measure.volume_eq_prod]
  infer_instance


theorem vol_place (o u v : Pt) (S : Set Pt) :
    volume (place o u v '' S) = ENNReal.ofReal |det u v| * volume S := by
  let L := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![u.1, v.1; u.2, v.2]
  have E : place o u v '' S = (fun p => -o + p) ⁻¹' (L '' S) := by
    ext p
    have e (q : Pt) : place o u v q = o + L q := by
      ext <;> simp [L, place] <;> ring
    simp only [mem_image, mem_preimage, e, eq_neg_add_iff_add_eq]
  rw [E, measure_preimage_add, Measure.addHaar_image_linearMap]
  simp [L, Matrix.det_fin_two, det, mul_comm]

theorem volR_place (o u v : Pt) (S : Set Pt) :
    volume.real (place o u v '' S) = |det u v| * volume.real S := by
  rw [measureReal_def, vol_place, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem vol_line (a u : Pt) :
    volume (range (fun t : ℝ => a + t • u)) = 0 := by
  have ss : range (fun t : ℝ => a + t • u) ⊆ place a u 0 '' univ := by
    rintro p ⟨t,rfl⟩
    exact ⟨(t,0), mem_univ _, by simp [place]⟩
  exact measure_mono_null ss (by rw [vol_place]; simp [det])

theorem vol_simplex : volume.real simplex = 1 / 2 := by
  let T := place (1,1) (-1,0) (0,-1) '' simplex
  have hT : IsCompact T := simplex_compact.image (cont_place _ _ _)
  have ht : volume.real T = volume.real simplex := by
    unfold T
    rw [volR_place]
    norm_num [det]
  have hU : simplex ∪ T = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨x,y⟩
    constructor
    · rintro (h|⟨⟨s,t⟩,h,H⟩)
      · simp [simplex] at h
        simp [h.1,h.2.1]; constructor <;> linarith [h.1,h.2.1,h.2.2]
      · simp [place] at H
        simp [simplex] at h
        simp only [mem_prod,mem_Icc]
        exact ⟨⟨by linarith [h.1,h.2.1,h.2.2,H.1], by linarith [h.1,H.1]⟩,
          ⟨by linarith [h.1,h.2.1,h.2.2,H.2], by linarith [h.2.1,H.2]⟩⟩
    · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
      dsimp at *
      rcases le_total (x+y) 1 with h|h
      · exact .inl ⟨hx,hy,h⟩
      · right
        exact ⟨(1-x,1-y), ⟨sub_nonneg.mpr hx',sub_nonneg.mpr hy',by dsimp; linarith⟩,
          by ext <;> simp [place]⟩
  have hI : volume (simplex ∩ T) = 0 := by
    apply measure_mono_null _ (vol_line (0,1) (1,-1))
    rintro ⟨x,y⟩ ⟨h,⟨s,t⟩,h',H⟩
    simp [place] at H
    simp [simplex] at h h'
    exact ⟨x, by ext <;> simp; linarith [h.2.2,h'.2.2,H.1,H.2]⟩
  have hu : volume.real (simplex ∪ T) = 1 := by
    rw [hU, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  have e := measureReal_union_add_inter hT.measurableSet
    simplex_compact.measure_lt_top.ne hT.measure_lt_top.ne (μ := volume)
  rw [hu,ht,measureReal_def, hI, ENNReal.toReal_zero] at e
  linarith

theorem vol_tri (a b c : Pt) : volume.real (tri a b c) = |br a b c| / 2 := by
  rw [tri, volR_place, vol_simplex, br]
  ring

end Soifer
