import Sharp
import Triangle
open Set MeasureTheory Filter
namespace PrescribedRectangle
noncomputable section

def standardTriangle : Set Plane := {x | inSimplex x}

theorem standardTriangle_body : ConvexBody standardTriangle := by
  have hc : IsClosed standardTriangle := by
    change IsClosed ({x : Plane | 0≤x.1} ∩ ({x : Plane | 0≤x.2} ∩ {x : Plane | x.1+x.2≤1}))
    exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  refine ⟨((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).of_isClosed_subset hc ?_,?_,?_⟩
  · intro p hp
    change 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤1 at hp
    exact ⟨⟨hp.1,by linarith [hp.2.1,hp.2.2]⟩,hp.2.1,by linarith [hp.1,hp.2.2]⟩
  · intro p hp q hq a b ha hb hab
    change 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤1 at hp
    change 0≤q.1 ∧ 0≤q.2 ∧ q.1+q.2≤1 at hq
    change 0≤a*p.1+b*q.1 ∧ 0≤a*p.2+b*q.2 ∧
      (a*p.1+b*q.1)+(a*p.2+b*q.2)≤1
    refine ⟨?_,?_,?_⟩
    · exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
    · exact add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1)
    · nlinarith [mul_le_mul_of_nonneg_left hp.2.2 ha, mul_le_mul_of_nonneg_left hq.2.2 hb]
  · let U : Set Plane := {x | 0<x.1 ∧ 0<x.2 ∧ x.1+x.2<1}
    have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    have hsub : U⊆standardTriangle := fun _ h=>⟨h.1.le,h.2.1.le,h.2.2.le⟩
    exact ⟨(1/4,1/4),interior_mono hsub (by rw [hU.interior_eq]; norm_num [U])⟩

theorem standardTriangle_area : area standardTriangle=1/2 := by
  have hK := standardTriangle_body
  have hproj : projection standardTriangle⊆Icc 0 1 := by
    rintro y ⟨p,hp,rfl⟩
    change 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤1 at hp
    exact ⟨hp.2.1,by linarith [hp.1,hp.2.2]⟩
  rw [slice_formula_restrict hK.1 measurableSet_Icc hproj]
  have hs (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : slice standardTriangle y=Icc 0 (1-y) := by
    ext x; change (0≤x ∧ 0≤y ∧ x+y≤1)↔ (0≤x ∧ x≤1-y)
    constructor
    · intro h; exact ⟨h.1,by linarith [h.2.2]⟩
    · intro h; exact ⟨h.1,hy.1,by linarith [h.2]⟩
  have hv (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : (volume : Measure ℝ).real (slice standardTriangle y)=1-y := by
    rw [hs y hy,Real.volume_real_Icc_of_le (sub_nonneg.mpr hy.2),sub_zero]
  rw [setIntegral_congr_fun measurableSet_Icc hv,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hid : IntervalIntegrable (fun y : ℝ=>y) volume 0 1 := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hid,intervalIntegral.integral_const,integral_id]
  norm_num

theorem sharp_half {R : ℝ} (h : Rectangle standardTriangle R) : R≤area standardTriangle/2 := by
  obtain ⟨p,u,v,hp,hu,hv,huv,hd,ha,_⟩ := h
  have hk := standardTriangle_body.1.isClosed
  have hmem {x : Plane} (hx : x∈frontier standardTriangle) : inSimplex x := by
    have hh := frontier_subset_closure hx
    rwa [hk.closure_eq] at hh
  rw [←ha,standardTriangle_area]
  exact (simplex_sharp p u v (hmem hp) (hmem hu) (hmem hv) (hmem huv) hd).trans (by norm_num)

theorem no_larger_factor (c : ℝ) (hc : 1/2<c) :
    ∃ K : Set Plane,ConvexBody K ∧ ¬Rectangle K (c*area K) := by
  refine ⟨standardTriangle,standardTriangle_body,fun h=>?_⟩
  have hh := sharp_half h
  rw [standardTriangle_area] at hh
  linarith

#print axioms no_larger_factor
end
end PrescribedRectangle
