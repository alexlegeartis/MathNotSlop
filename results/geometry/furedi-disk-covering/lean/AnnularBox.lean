import GridRounding
import Mathlib.Tactic.Linarith

namespace OSP.Furedi

theorem sector_rect (x y r r0 c s : ℝ)
    (hy : 0 ≤ y) (hyx : y ≤ x)
    (hrr : r*r = x*x+y*y) (hr0 : 0 ≤ r0) (hr : r0 ≤ r) (hr1 : r ≤ 1)
    (hc : 0 ≤ c) (hs : 0 ≤ s)
    (ht : c*c+s*s=1) (ha : c*c-s*s=2*c*s) :
    let X := c*x+s*y
    let Y := c*y-s*x
    r0*c ≤ X ∧ X ≤ 1 ∧ -s ≤ Y ∧ Y ≤ s := by
  dsimp
  set X := c*x+s*y
  set Y := c*y-s*x
  have hx : 0 ≤ x := hy.trans hyx
  have hX : 0 ≤ X := add_nonneg (mul_nonneg hc hx) (mul_nonneg hs hy)
  have hR : X*X+Y*Y = r*r := by
    calc
      X*X+Y*Y = (c*c+s*s)*(x*x+y*y) := by dsimp [X,Y]; ring
      _ = r*r := by rw [ht, one_mul, hrr]
  have hY₁ : -s*X ≤ c*Y := by
    dsimp [X,Y]
    nlinarith [congrArg (fun q : ℝ => y*q) ht]
  have hY₂ : c*Y ≤ s*X := by
    dsimp [X,Y]
    nlinarith [mul_nonneg (mul_nonneg hc hs) (sub_nonneg.mpr hyx),
      congrArg (fun q : ℝ => y*q) ha]
  have hSq : (c*Y)*(c*Y) ≤ (s*X)*(s*X) := by
    have e := mul_nonneg (sub_nonneg.mpr hY₂) (show 0 ≤ s*X+c*Y by linarith)
    nlinarith only [e]
  have ex : c*c*(r*r) ≤ X*X := by
    have e1 := congrArg (fun q : ℝ => q*X*X) ht
    have e2 := congrArg (fun q : ℝ => c*c*q) hR
    nlinarith only [e1,e2,hSq]
  have ey : Y*Y ≤ s*s*(r*r) := by
    have e1 := congrArg (fun q : ℝ => q*Y*Y) ht
    have e2 := congrArg (fun q : ℝ => s*s*q) hR
    nlinarith only [e1,e2,hSq]
  have h_r : 0 ≤ r := hr0.trans hr
  have hrc : c*r ≤ X := by
    by_contra! h
    have e := mul_pos (sub_pos.mpr h) (show 0 < c*r+X by linarith)
    nlinarith only [e,ex]
  have h_X1 : X ≤ 1 := by
    nlinarith [sq_nonneg Y,mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 1+r by linarith)]
  have hrsq : r*r ≤ 1 := by
    have ov := mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 1+r by linarith)
    nlinarith
  have hs2 : s*s*(r*r) ≤ s*s := mul_le_of_le_one_right (mul_nonneg hs hs) hrsq
  exact ⟨le_trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hr hc) hrc,
    h_X1,by nlinarith [ey.trans hs2],by nlinarith [ey.trans hs2]⟩

theorem algebraic_angle_constants :
    ∃ c s : ℝ, (12:ℝ)/13 ≤ c ∧ 0 ≤ s ∧ 2*s ≤ (23:ℝ)/30 ∧
      c*c+s*s=1 ∧ c*c-s*s=2*c*s := by
  let v := Real.sqrt 2
  let c := Real.sqrt ((2+v)/4)
  let s := Real.sqrt ((2-v)/4)
  have hv : v^2=2 := Real.sq_sqrt (by norm_num)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv1 : (140/99 : ℝ) ≤ v := by
    nlinarith [sq_nonneg (v-140/99)]
  have hv2 : v ≤ 2 := by nlinarith
  have hc : c^2=(2+v)/4 := Real.sq_sqrt (by linarith)
  have hs : s^2=(2-v)/4 := Real.sq_sqrt (by linarith)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨c,s,?_,hs0,?_,by nlinarith,?_⟩
  · nlinarith [sq_nonneg (c-12/13)]
  · nlinarith [sq_nonneg (2*s-23/30)]
  · have hm := congrArg (fun q : ℝ => q*s^2) hc
    have hq := congrArg (fun q : ℝ => q*((2+v)/4)) hs
    have hsq : (2*c*s)^2=(v/2)^2 := by nlinarith only [hm,hq,hv]
    have hn : 0 ≤ 2*c*s := by positivity
    have hp : (2*c*s) = v/2 := by nlinarith
    nlinarith

def flip (k : Bool) (x : ℝ) : ℝ := if k then -x else x

theorem flip_abs (x : ℝ) : ∃ k : Bool, flip k x = |x| := by
  by_cases h : 0 ≤ x
  · exact ⟨false, by simp [flip, abs_of_nonneg h]⟩
  · exact ⟨true, by simp [flip, abs_of_neg (lt_of_not_ge h)]⟩

theorem eight_rectangles (r0 : ℝ) (hr0 : 0 ≤ r0) :
    ∃ c s : ℝ, 0 ≤ s ∧ 2*s ≤ (23:ℝ)/30 ∧ (12:ℝ)/13 ≤ c ∧ c*c+s*s=1 ∧
    ∀ x y r : ℝ, r*r = x*x+y*y → r0 ≤ r → r ≤ 1 →
      ∃ sw i j : Bool,
        let a := flip i (if sw then y else x)
        let b := flip j (if sw then x else y)
        let X := c*a+s*b
        let Y := c*b-s*a
        r0*c ≤ X ∧ X ≤ 1 ∧ -s ≤ Y ∧ Y ≤ s := by
  obtain ⟨c,s,hc,hs,hs23,ht,ha⟩ := algebraic_angle_constants
  refine ⟨c,s,hs,hs23,hc,ht,?_⟩
  intro x y r hrr hr hr1
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  obtain ⟨i,hi⟩ := flip_abs x
  obtain ⟨j,hj⟩ := flip_abs y
  have hx : |x| * |x| = x*x := by simpa [pow_two] using (sq_abs x)
  have hy : |y| * |y| = y*y := by simpa [pow_two] using (sq_abs y)
  by_cases hh : |y| ≤ |x|
  · refine ⟨false,i,j,?_⟩
    simp only [Bool.false_eq_true, if_false, hi, hj]
    exact sector_rect _ _ r r0 c s (abs_nonneg _) hh (by simpa [hx,hy] using hrr) hr0 hr hr1 hc0 hs ht ha
  · refine ⟨true,j,i,?_⟩
    simp only [if_true, hj, hi]
    exact sector_rect _ _ r r0 c s (abs_nonneg _) (le_of_not_ge hh)
      (by simpa [hx,hy,add_comm] using hrr) hr0 hr hr1 hc0 hs ht ha

#print axioms eight_rectangles
#print axioms sector_rect
#print axioms algebraic_angle_constants
end OSP.Furedi
