import Potential
open Real Filter Set
open scoped Topology
noncomputable section
namespace BM
def center (s : ℝ) : ℝ := Real.sqrt (Real.exp (s-3)-1)

theorem center_nonneg (s : ℝ) : 0≤center s := Real.sqrt_nonneg _
theorem center_sq {s : ℝ} (hs : 3≤s) : (center s)^2=Real.exp (s-3)-1 := by
  apply Real.sq_sqrt
  have := Real.add_one_le_exp (s-3)
  linarith
theorem center_y {s : ℝ} (hs : 3≤s) : Y (center s)=s-3 := by
  unfold Y
  rw [center_sq hs]
  simp
theorem center_tends : Tendsto center atTop atTop := by
  unfold center
  exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-3) tendsto_id)))

theorem Y_close {x z : ℝ} (hx : 6≤x) (hz : |z|≤1) :
    |Y (x+z)-Y x| ≤ 6/x := by
  let r : ℝ := (1+(x+z)^2)/(1+x^2)
  have hr : 0<r := by dsimp [r]; positivity
  have hpos : 0<x := by linarith
  have hzp := abs_le.mp hz
  have hzsq : z^2≤1 := by nlinarith [mul_nonneg (show 0≤1-z by linarith) (show 0≤1+z by linarith)]
  have heq : r-1=(2*x*z+z^2)/(1+x^2) := by
    dsimp [r]
    field_simp
    <;> ring
  have hlow : -(3/x) ≤ r-1 := by
    rw [heq, le_div_iff₀ (by positivity : 0<1+x^2)]
    apply (mul_le_mul_iff_right₀ hpos).1
    field_simp
    nlinarith [mul_nonneg (show 0≤x^2 by positivity) (show 0≤z+1 by linarith),
      mul_nonneg (show 0≤x by positivity) (sq_nonneg z)]
  have hupp : r-1≤3/x := by
    rw [heq, div_le_div_iff₀ (by positivity : 0<1+x^2) hpos]
    nlinarith [mul_nonneg (show 0≤x^2 by positivity) (show 0≤1-z by linarith),
      mul_nonneg (show 0≤x by positivity) (show 0≤1-z^2 by linarith),
      mul_nonneg (show 0≤x by positivity) (show 0≤x-1 by linarith)]
  have hhalf : 1/2≤r := by
    have hh : 3/x≤1/2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith
  have hlogup := Real.log_le_sub_one_of_pos hr
  have hloglo := Real.one_sub_inv_le_log_of_pos hr
  have hrec : -(6/x)≤1-r⁻¹ := by
    have h₁ : 6*r/x≥3/x := by
      apply (div_le_div_iff_of_pos_right hpos).2
      linarith
    apply (mul_le_mul_iff_right₀ hr).1
    rw [mul_sub, mul_one, mul_inv_cancel₀ hr.ne']
    have h₂ : r * -(6/x)= -(6*r/x) := by ring
    rw [h₂]
    linarith
  have hdiff : Y (x+z)-Y x=Real.log r := by
    unfold Y
    dsimp [r]
    rw [Real.log_div (by positivity) (by positivity)]
  rw [hdiff, abs_le]
  constructor
  · linarith
  · have hh : 3/x≤6/x := by gcongr <;> norm_num
    linarith

theorem G_shift (t w : ℝ) (ht : t≠0) :
    G t (z0 t+w)=scale t*(Real.exp w*((1-4*t)*(1-w)-t*w^2)) := by
  unfold G scale
  rw [Real.exp_add]
  rw [← mul_assoc]
  congr 1
  unfold z0
  field_simp
  <;> ring

theorem G_shift_lower {t w d : ℝ} (ht : 0<t) (htd : t≤d)
    (hd : 0<d) (hd' : d≤1/8) (hw : |w|≤d) :
    (1-8*d)*scale t≤G t (z0 t+w) := by
  rw [G_shift t w ht.ne']
  have hww := abs_le.mp hw
  have hw2 : w^2≤d^2 := by nlinarith [mul_nonneg (show 0≤d-w by linarith) (show 0≤d+w by linarith)]
  have hd2 : d^2≤d := by nlinarith [mul_nonneg (show 0≤d by positivity) (show 0≤1-d by linarith)]
  have hpoly : 1-7*d≤(1-4*t)*(1-w)-t*w^2 := by
    have ha : 0≤1-4*t := by linarith
    have hb : (1-4*t)*(1-d)≤(1-4*t)*(1-w) := mul_le_mul_of_nonneg_left (by linarith) ha
    have hc : t*w^2≤d := by
      have hm := mul_le_mul_of_nonneg_left (hw2.trans hd2) (le_of_lt ht)
      nlinarith [mul_nonneg (show 0≤d by positivity) (show 0≤1-t by linarith)]
    nlinarith [mul_nonneg (show 0≤t by positivity) (show 0≤d by positivity)]
  have hb : 0≤1-7*d := by linarith
  have hc : 1-d≤Real.exp w := by linarith [Real.add_one_le_exp w]
  have hprod := mul_le_mul hc hpoly hb (Real.exp_nonneg w)
  have h : 1-8*d≤Real.exp w*((1-4*t)*(1-w)-t*w^2) := by nlinarith [sq_nonneg d]
  calc
    (1-8*d)*scale t=scale t*(1-8*d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)

theorem window_lower (d : ℝ) (hd : 0<d) (hd' : d≤1/8) :
    ∀ᶠ s in atTop, ∀ z : ℝ, |z|≤1 →
      (1-8*d)*scale (1/s)≤potential (1/s) (center s+z) := by
  filter_upwards [eventually_ge_atTop (3:ℝ), eventually_gt_atTop (0:ℝ),
    (tendsto_atTop.1 center_tends) (max 6 (6/d)),
    eventually_ge_atTop (1/d)] with s h3 hs hc hsd
  intro z hz
  have hx : 6≤center s := (le_max_left _ _).trans hc
  have hxx : 6/d≤center s := (le_max_right _ _).trans hc
  have htt : 0<1/s := by positivity
  have htd : 1/s≤d := by
    apply (div_le_iff₀ hs).2
    have := (div_le_iff₀ hd).1 hsd
    nlinarith
  have hz0 : z0 (1/s)=s-3 := by unfold z0; field_simp
  have hy : Y (center s)=z0 (1/s) := by rw [hz0,center_y h3]
  let w := Y (center s+z)-z0 (1/s)
  have hw : |w|≤d := by
    dsimp [w]; rw [←hy]
    refine (Y_close hx hz).trans ?_
    apply (div_le_iff₀ (show 0<center s by linarith)).2
    have := (div_le_iff₀ hd).1 hxx
    nlinarith
  have hY : Y (center s+z)=z0 (1/s)+w := by dsimp [w]; ring
  rw [potential_eq]
  unfold P
  have hG := G_shift_lower htt htd hd hd' hw
  rw [← hY] at hG
  linarith [R_nonneg (le_of_lt htt) (Y_nonneg (center s+z))]
end BM

