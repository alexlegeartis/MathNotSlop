import Kernel
open Set MeasureTheory
namespace BKV
lemma cut_exact {k : ℕ} {μ : Measure (Sample k)} [IsProbabilityMeasure μ]
    (hμ : UnitExpLaw μ) (i : Fin k) {a r x : ℝ} (ha : 0<a) (hr : 0<r) (hx : 0<x) :
    (∫ z, cut a x (r*z i) ∂μ) = ∫ t in (0:ℝ)..(x/r), Real.exp ((a*r-1)*t) := by
  have hm : Measurable (fun t : ℝ => cut a x (r*t)) :=
    (cut_meas a x).comp (by fun_prop)
  rw [hμ.marginal i _ hm ⟨Real.exp (a*x),fun t => cut_abs_le (y:=r*t) ha.le⟩]
  have h : (fun t : ℝ => cut a x (r*t)*Real.exp (-t)) =
      (Iic (x/r)).indicator (fun t => Real.exp ((a*r-1)*t)) := by
    funext t
    have hh : r*t≤x ↔ t≤x/r := by rw [le_div_iff₀ hr,mul_comm]
    by_cases ht : t≤x/r
    · rw [cut,if_pos (hh.2 ht),Set.indicator_of_mem (show t∈Iic (x/r) from ht),←Real.exp_add]
      congr 1 <;> ring
    · rw [cut,if_neg (fun h => ht (hh.1 h)),Set.indicator_of_notMem (show t∉Iic (x/r) from ht),zero_mul]
  rw [h,setIntegral_indicator measurableSet_Iic]
  have he : Ioi (0:ℝ)∩Iic (x/r)=Ioc 0 (x/r) := rfl
  rw [he,←intervalIntegral.integral_of_le (div_pos hx hr).le]
lemma density_two {μ : Measure (Sample 1)} [IsProbabilityMeasure μ]
    (hμ : UnitExpLaw μ) {a b x : ℝ} (ha : 0<a) (hab : a≤b) (hx : 0<x) :
    density μ (a,fun _ => 1/b) x =
      if a=b then a*b*x*Real.exp (-a*x)
      else a*b/(b-a)*(Real.exp (-a*x)-Real.exp (-b*x)) := by
  have hb := ha.trans_le hab
  rw [density, if_pos hx]
  simp only [waiting, Fin.sum_univ_one]
  rw [cut_exact hμ (0 : Fin 1) ha (one_div_pos.mpr hb) hx]
  split_ifs with he
  · subst b
    rw [show a*(1/a)-1 = 0 by field_simp; ring]
    simp [intervalIntegral.integral_const,div_one,div_div_eq_mul_div]
    <;> ring
  · let c := a*(1/b)-1
    have hc : c ≠ 0 := by
      rw [show c=(a-b)/b by unfold c; field_simp [hb.ne'] <;> ring]
      exact div_ne_zero (sub_ne_zero.mpr he) hb.ne' 
    have hI : (∫ t in (0:ℝ)..(x/(1/b)), Real.exp (c*t)) =
        Real.exp (c*(x/(1/b)))/c - Real.exp (c*0)/c := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => Real.exp (c*t)/c)
      · intro t _
        simpa [hc] using (((hasDerivAt_id' t).const_mul c).exp.div_const c)
      · exact (show Continuous (fun t : ℝ => Real.exp (c*t)) by fun_prop).intervalIntegrable _ _
    rw [hI,mul_zero,Real.exp_zero]
    have hE : Real.exp (-a*x)*Real.exp (c*(x/(1/b))) = Real.exp (-b*x) := by
      rw [← Real.exp_add]
      congr 1
      unfold c
      field_simp
      <;> ring
    have hba : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hC : c = -(b-a)/b := by unfold c; field_simp; ring
    rw [← hE]
    generalize Real.exp (c*(x/(1/b))) = y
    rw [hC]
    field_simp
    <;> ring
end BKV
