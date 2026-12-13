import Shape
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
open Set
namespace Alexander

noncomputable def rad (a x : ℝ) : ℝ := Real.sqrt (1-(a*x)^2)

theorem rad_arg_pos {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1-(a*x)^2 := by
  have ha0 : 0 ≤ a*x := mul_nonneg ha hx.1
  have ha1 : a*x < 1 :=
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 ha : a*x≤a).trans_lt ha'
  have := mul_lt_mul_of_pos_right ha1 (show 0<a*x+1 by linarith)
  nlinarith only [this]

theorem rad_pos {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 < rad a x := Real.sqrt_pos.2 (rad_arg_pos ha ha' hx)

theorem rad_sq {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : x ∈ Icc (0:ℝ) 1) : rad a x ^ 2 = 1-(a*x)^2 :=
  Real.sq_sqrt (rad_arg_pos ha ha' hx).le

theorem rad_deriv {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (rad a) (-(a^2*x)/rad a x) x := by
  have h := (Real.hasDerivAt_sqrt (rad_arg_pos ha ha' hx).ne').comp x
    ((((hasDerivAt_id x).const_mul a).pow 2).const_sub 1)
  have hr := rad_pos ha ha' hx
  convert! h using 1
  · unfold rad
    norm_num [id_eq]
    field_simp [(Real.sqrt_pos.2 (rad_arg_pos ha ha' hx)).ne']

theorem asinD1 {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => Real.arcsin (a*t)) (a/rad a x) x := by
  have hx0 : 0≤a*x := mul_nonneg ha hx.1
  have hx1 : a*x<1 :=
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 ha : a*x≤a).trans_lt ha'
  have h := (Real.hasDerivAt_arcsin (by linarith : a*x≠-1) hx1.ne).comp x
    ((hasDerivAt_id x).const_mul a)
  convert! h using 1
  · simp [rad, div_eq_mul_inv, mul_comm]

theorem asinD2 {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => a/rad a t) (a^3*x/(rad a x)^3) x := by
  have hpos := rad_pos ha ha' hx
  have h := (hasDerivAt_const x a).div (rad_deriv ha ha' hx) hpos.ne'
  convert! h using 1
  · field_simp [hpos.ne']
    ring

noncomputable def ratio (a b x : ℝ) := rad a x/rad b x

theorem ratio_cube_deriv {a b x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => ratio a b t ^ 3)
       (3*x*(b^2-a^2)*rad a x/(rad b x)^5) x := by
  have hp := rad_pos ha ha' hx
  have hq := rad_pos hb hb' hx
  have h := ((rad_deriv ha ha' hx).div (rad_deriv hb hb' hx) hq.ne').pow 3
  have he : b^2 * rad a x ^ 2-a^2 * rad b x ^ 2 = b^2-a^2 := by
    rw [rad_sq ha ha' hx,rad_sq hb hb' hx]
    ring
  convert! h using 1
  · norm_num [Pi.div_apply]
    field_simp [hp.ne', hq.ne']
    linear_combination (-x)*he

#print axioms ratio_cube_deriv
end Alexander
