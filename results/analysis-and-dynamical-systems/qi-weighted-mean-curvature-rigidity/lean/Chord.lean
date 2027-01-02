import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
open Set MeasureTheory
namespace QiScalar
lemma strict_chord {x y : ℝ} {Y : ℝ → ℝ} (h : x < y)
    (hc : Continuous Y) (hs : StrictConvexOn ℝ (Icc x y) Y) :
    2*(∫ t in x..y, Y t) < (y-x)*(Y x+Y y) := by
  have h1 : x ∈ Icc x y := left_mem_Icc.mpr h.le
  have h2 : y ∈ Icc x y := right_mem_Icc.mpr h.le
  have hp := sub_pos.mpr h
  have sym (u : ℝ) (hu : u ∈ Ioc x y) : Y u + Y (x+y-u) ≤ Y x + Y y := by
    let a := (y-u)/(y-x)
    let b := (u-x)/(y-x)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu.2) hp.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu.1.le) hp.le
    have e : a+b=1 := by unfold a b; field_simp; ring
    have f := hs.convexOn.2 h1 h2 ha hb e
    have g := hs.convexOn.2 h2 h1 ha hb e
    simp only [smul_eq_mul] at f g
    rw [show a*x+b*y=u by unfold a b; field_simp; ring] at f
    rw [show a*y+b*x=x+y-u by unfold a b; field_simp; ring] at g
    nlinarith [congrArg (fun q : ℝ => q*(Y x+Y y)) e]
  have hm := hs.2 h1 h2 h.ne (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  simp only [smul_eq_mul] at hm
  have hr : Continuous (fun t => Y (x+y-t)) := by fun_prop
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun t => Y t + Y (x+y-t)) (g:=fun _ => Y x + Y y) h
    (hc.add hr).continuousOn continuousOn_const sym
    ⟨(x+y)/2,⟨by linarith,by linarith⟩,by
      rw [show x+y-(x+y)/2=(x+y)/2 by ring]
      rw [show 1/2*x+1/2*y=(x+y)/2 by ring] at hm
      linarith⟩
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,show x+y-y=x by ring,show x+y-x=y by ring,
    intervalIntegral.integral_const,smul_eq_mul] at hi
  linarith
end QiScalar
