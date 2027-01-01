import Boundary
open Complex MeasureTheory Set Real
open scoped ENNReal
namespace WAT
noncomputable section

-- The two orientations of uniform angular measure give the same law.
theorem refl_m : m.map (fun t:ℝ=>2*π-t)=m := by
  let f:ℝ→ℝ:=fun t=>2*π-t
  have hf : Measurable f := by fun_prop
  unfold m
  rw [Measure.map_smul]
  congr 1
  letI : IsFiniteMeasure (volume.restrict angles) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact angles_compact.measure_lt_top⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hf measurableSet_Iic, Measure.restrict_apply (hf measurableSet_Iic),Measure.restrict_apply measurableSet_Iic]
  by_cases ht : t<0
  · have H1 : f ⁻¹' Iic t ∩ angles=∅ := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_Iic,Set.notMem_empty,iff_false]
      intro H; have hh : x≤2*π := H.2.2
      have hh' : 2*π-x≤t := H.1
      linarith
    have H2 : Iic t ∩ angles=∅ := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_Iic,Set.notMem_empty,iff_false]
      intro H; have hh : 0≤x := H.2.1
      linarith [H.1]
    rw [H1,H2]
  · have ht0 : 0≤t := le_of_not_gt ht
    by_cases hT : 2*π≤t
    · have H1 : f ⁻¹' Iic t ∩ angles=angles := inter_eq_right.mpr (fun x hx=>by
        change 2*π-x≤t
        linarith [hx.1])
      have H2 : Iic t ∩ angles=angles := inter_eq_right.mpr (fun x hx=>hx.2.trans hT)
      rw [H1,H2]
    · have ht1 : t≤2*π := (lt_of_not_ge hT).le
      have H1 : f ⁻¹' Iic t ∩ angles=Icc (2*π-t) (2*π) := by
        ext x
        change ((2*π-x≤t) ∧ (0≤x ∧ x≤2*π)) ↔ (2*π-t≤x ∧ x≤2*π)
        constructor
        · intro H; exact ⟨by linarith [H.1],H.2.2⟩
        · intro H; exact ⟨by linarith [H.1],by linarith [H.1],H.2⟩
      have H2 : Iic t ∩ angles=Icc 0 t := by
        ext x
        change (x≤t ∧ (0≤x ∧ x≤2*π)) ↔ (0≤x ∧ x≤t)
        exact ⟨fun H=>⟨H.2.1,H.1⟩,fun H=>⟨H.2,H.1,H.2.trans ht1⟩⟩
      rw [H1,H2,Real.volume_Icc,Real.volume_Icc]
      congr 1
      ring

theorem cis_period (t:ℝ) : cis (2*π-t)=cis (-t) := by
  have H : cis (2*π)=1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
  rw [sub_eq_add_neg,cis_add,H,one_mul]

theorem circleLaw_eq : circleLaw=m.map cis := by
  unfold circleLaw
  have H : (fun t:ℝ=>cis (-t))=cis ∘ (fun t:ℝ=>2*π-t) := by
    funext t
    exact (cis_period t).symm
  rw [H,←Measure.map_map cis_cont.measurable (by fun_prop),refl_m]

theorem circle_ac_positive {φ h} (hd:BoundaryData φ h)
    (hac:((m.restrict (unitSet h)).map (negPhase ∘ ratio h))≪volume) :
    (m.restrict (unitSet h)).map (ratio h) ≪ m.map cis := by
  rw [←circleLaw_eq]
  exact circle_ac hd hac

end
end WAT
