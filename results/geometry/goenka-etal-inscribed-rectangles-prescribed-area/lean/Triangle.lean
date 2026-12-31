import Lebesgue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set
namespace PrescribedRectangle
lemma cap_triangle_area {C : Set Plane} (hc : IsCompact C) (hv : Convex ℝ C)
    (hp : 0 < area C) {w T x : ℝ} (hw : 0 < w) (ht : 0 < T)
    (h0 : (0,0) ∈ C) (h1 : (w,0) ∈ C) (hx : (x,T) ∈ C)
    (hproj : projection C ⊆ Icc 0 T) : w*T/2 ≤ area C := by
  let f := fun y : ℝ => (volume : Measure ℝ).real (slice C y)
  have he : area C = ∫ y in Icc 0 T, f y :=
    slice_formula_restrict hc measurableSet_Icc hproj
  have hf : IntegrableOn f (Icc 0 T) := by
    by_contra hn
    rw [he, integral_undef hn] at hp
    exact lt_irrefl _ hp
  have hg : Continuous (fun y : ℝ => w - (w/T)*y) := by fun_prop
  rw [he]
  calc
    w*T/2 = ∫ y in Icc 0 T, w - (w/T)*y := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le]
      have hi : IntervalIntegrable (fun y : ℝ=>w/T*y) volume 0 T := (show Continuous (fun y : ℝ=>w/T*y) by fun_prop).intervalIntegrable _ _
      rw [
        intervalIntegral.integral_sub intervalIntegrable_const hi,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id, smul_eq_mul]
      field_simp
      ring
    _ ≤ _ := by
      refine setIntegral_mono_on (hg.integrableOn_Icc) hf measurableSet_Icc ?_
      intro y hy
      let r := y/T
      have hr : 0 ≤ r := div_nonneg hy.1 ht.le
      have hR : r ≤ 1 := (div_le_one ht).mpr hy.2
      have pt : ∀ a : ℝ, (a,0) ∈ C → (1-r)*a+r*x ∈ slice C y := by
        intro a ha
        have h := hv ha hx (sub_nonneg.mpr hR) hr (sub_add_cancel 1 r)
        change ((1-r)*a+r*x,y) ∈ C
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          show r*T = y from div_mul_cancel₀ y ht.ne'] using h
      have hs := (slice_convex hv y).ordConnected.out (pt 0 h0) (pt w h1)
      have hd : (1-r)*0+r*x ≤ (1-r)*w+r*x := by nlinarith
      have hm := measureReal_mono (μ := volume) hs (slice_compact hc y).measure_lt_top.ne
      rw [Real.volume_real_Icc_of_le hd] at hm
      change w - (w/T)*y ≤ (volume : Measure ℝ).real (slice C y)
      convert hm using 1
      unfold r
      ring
end PrescribedRectangle
