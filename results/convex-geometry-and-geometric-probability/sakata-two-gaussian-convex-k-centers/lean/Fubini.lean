import Wedge
import MassScale
import Potential
import Mathlib.MeasureTheory.Integral.Pi
namespace Sakata
open Set MeasureTheory Real
noncomputable section

def cutG (ρ A:ℝ) : ℝ→ℝ := (Icc (-A) A).indicator (G ρ)
lemma cutG_int (ρ A:ℝ) : (∫ t,cutG ρ A t)=massInterval ρ A :=
  integral_indicator measurableSet_Icc
lemma cutG_of_absv (ρ A t:ℝ) (h:|t|≤A) : cutG ρ A t=G ρ t :=
  indicator_of_mem (show t∈Icc (-A) A from abs_le.mp h) _
lemma cutG_of_not_absv (ρ A t:ℝ) (h:¬|t|≤A) : cutG ρ A t=0 :=
  indicator_of_notMem (show t∉Icc (-A) A from fun ht=>h (abs_le.mpr ht)) _
lemma cutG_prod (n:ℕ) (ρ η:ℝ) (u:Fin n→ℝ) :
  (∏ i,cutG ρ η (u i)) = if ∀ i, |u i|≤η then ∏ i,G ρ (u i) else 0 := by
  classical
  split_ifs with h
  · apply Finset.prod_congr rfl
    intro i hi; exact cutG_of_absv _ _ _ (h i)
  · push_neg at h
    obtain ⟨i,hi⟩:=h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (cutG_of_not_absv ρ η _ (not_le.mpr hi))

lemma wedge_fiber_factor {n:ℕ} (w η ρ s t:ℝ) (u:ℝ × (ℝ × (Fin n→ℝ))) :
    (wedge n w η).indicator (g ρ (axis n s)) (t,u)=
      if t∈Icc (0:ℝ) 1 then G ρ (s-t)*(cutG ρ (w*t) u.1 * (cutG ρ (η*f t) u.2.1 * ∏ i, cutG ρ η (u.2.2 i))) else 0 := by
  classical
  by_cases ht:t∈Icc (0:ℝ) 1
  · rw [if_pos ht]
    by_cases hy:|u.1|≤w*t
    · by_cases hz:|u.2.1|≤η*f t
      · by_cases he:∀ i,|u.2.2 i|≤η
        · rw [indicator_of_mem (show (t,u)∈wedge n w η from ⟨ht,hy,hz,he⟩),axis_factor,
            cutG_of_absv _ _ _ hy,cutG_of_absv _ _ _ hz,cutG_prod,if_pos he]
          ring
        · rw [indicator_of_notMem (show (t,u)∉wedge n w η from fun h=>he h.2.2.2),cutG_prod,if_neg he,mul_zero,mul_zero,mul_zero]
      · rw [indicator_of_notMem (show (t,u)∉wedge n w η from fun h=>hz h.2.2.1),cutG_of_not_absv _ _ _ hz,zero_mul,mul_zero,mul_zero]
    · rw [indicator_of_notMem (show (t,u)∉wedge n w η from fun h=>hy h.2.1),cutG_of_not_absv _ _ _ hy,zero_mul,mul_zero]
  · rw [if_neg ht,indicator_of_notMem (show (t,u)∉wedge n w η from fun h=>ht h.1)]

lemma fiber_integral {n:ℕ} (w η ρ s t:ℝ) :
    (∫ u:ℝ × (ℝ × (Fin n→ℝ)), (wedge n w η).indicator (g ρ (axis n s)) (t,u)) =
      (Icc (0:ℝ) 1).indicator (fun v=> G ρ (s-v)*massInterval ρ (w*v)*massInterval ρ (η*f v)*(massInterval ρ η)^n) t := by
  classical
  simp_rw [wedge_fiber_factor]
  by_cases ht:t∈Icc (0:ℝ) 1
  · simp only [if_pos ht,indicator_of_mem ht]
    rw [integral_const_mul]
    change G ρ (s-t)*(∫ u:ℝ × (ℝ × (Fin n→ℝ)), cutG ρ (w*t) u.1 * (cutG ρ (η*f t) u.2.1 * ∏ i,cutG ρ η (u.2.2 i)))=_
    have H1 : (∫ u:ℝ × (ℝ × (Fin n→ℝ)), cutG ρ (w*t) u.1 * (cutG ρ (η*f t) u.2.1 * ∏ i,cutG ρ η (u.2.2 i))) =
        (∫ y:ℝ, cutG ρ (w*t) y)*(∫ v:ℝ × (Fin n→ℝ),cutG ρ (η*f t) v.1 * ∏ i,cutG ρ η (v.2 i)) :=
      integral_prod_mul (μ:=volume) (ν:=volume) (cutG ρ (w*t)) (fun v:ℝ × (Fin n→ℝ)=>cutG ρ (η*f t) v.1 * ∏ i,cutG ρ η (v.2 i))
    have H2 : (∫ v:ℝ × (Fin n→ℝ),cutG ρ (η*f t) v.1 * ∏ i,cutG ρ η (v.2 i)) =
        (∫ z:ℝ,cutG ρ (η*f t) z)*(∫ v:Fin n→ℝ,∏ i,cutG ρ η (v i)) :=
      integral_prod_mul (μ:=volume) (ν:=volume) (cutG ρ (η*f t)) (fun v:Fin n→ℝ=>∏ i,cutG ρ η (v i))
    rw [H1,H2,integral_fintype_prod_volume_eq_pow,cutG_int,cutG_int,cutG_int,Fintype.card_fin]
    ring
  · simp [ht,indicator_of_notMem]

theorem axial_formula (n:ℕ) {w η:ℝ} (hw:0<w) (hη:0<η) (ρ s:ℝ) :
    potential (wedge n w η) ρ (axis n s)=
    (massInterval ρ η)^n * ∫ t in Icc (0:ℝ) 1,G ρ (s-t)*massInterval ρ (w*t)*massInterval ρ (η*f t) := by
  have hK:=wedge_compact n hw.le hη.le
  have hi := (pot_integrable hK ρ (axis n s)).integrable_indicator hK.measurableSet
  unfold potential
  rw [← integral_indicator hK.measurableSet,Measure.volume_eq_prod,integral_prod _ hi]
  simp_rw [fiber_integral,integral_indicator measurableSet_Icc]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by ring
end
end Sakata
