import Near
open scoped ENNReal
open Set Filter Topology
namespace KMW
noncomputable section

lemma half_rpow {s t : ℝ} (hs : 0<s) :
    (s/2)^t=(2:ℝ)^(-t)*s^t := by
  rw [Real.div_rpow hs.le (by norm_num),Real.rpow_neg (by norm_num),div_eq_mul_inv,mul_comm]
lemma half_inverse_pow {s : ℝ} (hs : 0<s) : (s/2)^(-a)≤2*s^(-a) := by
  rw [half_rpow hs,neg_neg]
  exact mul_le_mul_of_nonneg_right (rpow_small_const (by norm_num) (by norm_num [a])) (Real.rpow_nonneg hs.le _)
lemma half_inverse_deriv {s : ℝ} (hs : 0<s) : (s/2)^(-a-1)≤4*s^(-a-1) := by
  rw [half_rpow hs]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
  have H := Real.rpow_le_rpow_of_exponent_le (x:=2) (by norm_num) (show -(-a-1)≤2 by norm_num [a])
  rw [show (2:ℝ)^(2:ℝ)=4 by norm_num] at H
  simpa using H
lemma small_exp_bound {s : ℝ} (hs : 0≤s) (h2 : s≤2) : s^(1-a)≤2 :=
  (Real.rpow_le_rpow hs h2 (by norm_num [a])).trans (rpow_small_const (by norm_num) (by norm_num [a]))

variable {δ L : ℝ} (D : RegularMeasure δ L) (hδ : 0<δ)

include hδ in
lemma far_notMem {z : ℂ} (hzF : 2*δ≤‖xarg z‖) : z∉D.E := by
  intro he
  have H := D.near z he
  unfold xarg at hzF
  rw [norm_sub_rev] at hzF
  linarith
lemma d_ratio {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) (hn : den D z≠0) :
    d D z=xarg z*(M D z/den D z) := by
  classical
  rw [d_eq_x_sub_v,v,if_neg hzE]
  have he : xarg z = xarg z*den D z/den D z := by field_simp
  conv_lhs => lhs; rw [he]
  rw [←sub_div,←mul_div_assoc]
  congr 1
  unfold den
  ring

include hδ in
lemma far_H {z : ℂ} (hzF : 2*δ≤‖xarg z‖) :
    ‖H D.μ z‖≤2*‖xarg z‖^(-a) := by
  have hp : 0<‖xarg z‖ := by linarith
  have hr : ‖xarg z‖/2≤rad D z := by simpa [xarg,norm_sub_rev] using rad_far D (by simpa [xarg,norm_sub_rev] using hzF)
  exact (H_upper D (far_notMem D hδ hzF) (by positivity) hr).trans (half_inverse_pow hp)
include hδ in
lemma far_M {z : ℂ} (hz : z∈disk) (hzF : 2*δ≤‖xarg z‖) :
    ‖M D z‖≤4*c δ := by
  have hp : 0<‖xarg z‖ := by linarith
  unfold M A
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cpos hδ).le]
  calc
    _ ≤ (c δ*(2*‖xarg z‖^(-a)))*‖xarg z‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (far_H D hδ hzF) (cpos hδ).le) (norm_nonneg _)
    _ = 2*c δ*‖xarg z‖^(1-a) := by rw [show 1-a=(-a)+1 by ring,Real.rpow_add hp,Real.rpow_one]; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (small_exp_bound (norm_nonneg _) (xarg_norm_le z hz)) (cpos hδ).le]
include hδ in
lemma far_ratio {z : ℂ} (hz : z∈disk) (hzF : 2*δ≤‖xarg z‖) :
    ‖M D z/den D z‖≤2*K*c δ := by
  have hE := far_notMem D hδ hzF
  rw [norm_div,div_eq_mul_inv]
  calc
    _ ≤ (4*c δ)*(K/2) := mul_le_mul (far_M D hδ hz hzF) (by simpa [one_div] using inv_den D hδ hz hE) (inv_nonneg.mpr (norm_nonneg _)) (by positivity [cpos hδ])
    _ = _ := by ring

include hδ in
lemma far_amp {z : ℂ} (hz : z∈disk) (hzF : 2*δ≤‖xarg z‖) :
    ‖d D z‖≤2*K*c δ*‖xarg z‖ := by
  have hE := far_notMem D hδ hzF
  rw [d_ratio D hz hE (den_nonzero D hδ hz hE),norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (far_ratio D hδ hz hzF) (norm_nonneg _)

lemma ratio_gap {m n : ℂ} (hm : 2+m≠0) (hn : 2+n≠0) :
    m/(2+m)-n/(2+n)=2*(m-n)/((2+m)*(2+n)) := by rw [div_sub_div _ _ hm hn]; congr 1; ring
include hδ in
lemma ratio_gap_bound {z w : ℂ} (hz : z∈disk) (hw : w∈disk) (hzE : z∉D.E) (hwE : w∉D.E) :
    ‖M D z/den D z-M D w/den D w‖≤(K^2/2)*‖M D z-M D w‖ := by
  have H := ratio_gap (den_nonzero D hδ hz hzE) (den_nonzero D hδ hw hwE)
  change M D z/den D z-M D w/den D w=2*(M D z-M D w)/(den D z*den D w) at H
  rw [H,norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,div_eq_mul_inv,mul_inv]
  calc
    _ ≤ 2*‖M D z-M D w‖*((K/2)*(K/2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (by simpa [one_div] using inv_den D hδ hz hzE)
        (by simpa [one_div] using inv_den D hδ hw hwE)
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity [Kpos])
    _ = _ := by ring

include hδ in
lemma far_M_gap {z w : ℂ} (hz : z∈disk) (hw : w∈disk)
    (hzF : 2*δ≤‖xarg z‖) (hwF : 2*δ≤‖xarg w‖) (h : ‖z-w‖≤‖xarg z‖/4) :
    ‖M D z-M D w‖≤34*c δ*‖z-w‖*‖xarg z‖^(-a) := by
  let s := ‖xarg z‖
  let hzw := ‖z-w‖
  have hp : 0<s := by linarith
  have hwx : ‖xarg w‖≤2*s := by
    have H := norm_sub_le (xarg w-xarg z) (-xarg z)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,xarg_gap,norm_sub_rev] at H
    linarith
  have hzE := far_notMem D hδ hzF
  have hwE := far_notMem D hδ hwF
  have hr : s/2≤rad D z := by simpa [s,xarg,norm_sub_rev] using rad_far D (by simpa [s,xarg,norm_sub_rev] using hzF)
  have HG := H_gap D hz hw hzE hwE (show 0<s/2 by positivity) hr (by linarith : hzw≤(s/2)/2)
  have HH : ‖H D.μ z-H D.μ w‖≤16*hzw*s^(-a-1) := by
    exact HG.trans (by nlinarith [mul_le_mul_of_nonneg_left (half_inverse_deriv hp) (by positivity : 0≤4*hzw)])
  have he : M D z-M D w=(c δ:ℂ)*(H D.μ z*(xarg z-xarg w)+xarg w*(H D.μ z-H D.μ w)) := by unfold M A; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cpos hδ).le]
  have HT := norm_add_le (H D.μ z*(xarg z-xarg w)) (xarg w*(H D.μ z-H D.μ w))
  simp only [norm_mul,xarg_gap] at HT
  apply (mul_le_mul_of_nonneg_left HT (cpos hδ).le).trans
  calc
      _ ≤ c δ*((2*s^(-a))*hzw+(2*s)*(16*hzw*s^(-a-1))) := by
        exact add_le_add (mul_le_mul_of_nonneg_right (far_H D hδ hzF) (norm_nonneg _))
          (mul_le_mul hwx HH (norm_nonneg _) (by positivity)) |> fun h=>mul_le_mul_of_nonneg_left h (cpos hδ).le
      _ = _ := by
        have E : s*s^(-a-1)=s^(-a) := by
          calc
            _ = s^(1:ℝ)*s^(-a-1) := by rw [Real.rpow_one]
            _ = _ := by rw [←Real.rpow_add hp,show 1+(-a-1)= -a by ring]
        calc
          _ = c δ*(2*s^(-a)*hzw+32*hzw*(s*s^(-a-1))) := by ring
          _ = _ := by rw [E]; ring
include hδ in
lemma far_close {z w : ℂ} (hz : z∈disk) (hw : w∈disk)
    (hzF : 2*δ≤‖xarg z‖) (hwF : 2*δ≤‖xarg w‖) (h : ‖z-w‖≤‖xarg z‖/4) :
    ‖d D z-d D w‖≤(2*K+68*K^2)*c δ*‖z-w‖ := by
  let s := ‖xarg z‖
  have hp : 0<s := by linarith
  have hwx : ‖xarg w‖≤2*s := by
    have H := norm_sub_le (xarg w-xarg z) (-xarg z)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,xarg_gap,norm_sub_rev] at H
    linarith
  have hzE := far_notMem D hδ hzF
  have hwE := far_notMem D hδ hwF
  rw [d_ratio D hz hzE (den_nonzero D hδ hz hzE),d_ratio D hw hwE (den_nonzero D hδ hw hwE)]
  rw [show xarg z*(M D z/den D z)-xarg w*(M D w/den D w)=
    (xarg z-xarg w)*(M D z/den D z)+xarg w*(M D z/den D z-M D w/den D w) by ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,xarg_gap]
  calc
    _ ≤ ‖z-w‖*(2*K*c δ)+(2*s)*((K^2/2)*(34*c δ*‖z-w‖*s^(-a))) := by
      gcongr
      · exact far_ratio D hδ hz hzF
      · exact (ratio_gap_bound D hδ hz hw hzE hwE).trans (mul_le_mul_of_nonneg_left (far_M_gap D hδ hz hw hzF hwF h) (by positivity))
    _ = 2*K*c δ*‖z-w‖+34*K^2*c δ*‖z-w‖*s^(1-a) := by
      rw [show 1-a=1+(-a) by ring,Real.rpow_add hp,Real.rpow_one]
      ring
    _ ≤ _ := by
      have H := small_exp_bound (norm_nonneg _) (xarg_norm_le z hz)
      nlinarith [mul_le_mul_of_nonneg_left H (by positivity [cpos hδ] : 0≤34*K^2*c δ*‖z-w‖)]
include hδ in
theorem far_holder {z w : ℂ} (hz : z∈disk) (hw : w∈disk)
    (hzF : 2*δ≤‖xarg z‖) (hwF : 2*δ≤‖xarg w‖) :
    ‖d D z-d D w‖≤(40*K+136*K^2)*c δ*‖z-w‖^β := by
  have h2 : ‖z-w‖≤2 := (norm_sub_le _ _).trans (by linarith [(show ‖z‖≤1 from hz),(show ‖w‖≤1 from hw)])
  have hl := linear_global (norm_nonneg _) h2
  by_cases hh : ‖z-w‖≤‖xarg z‖/4
  · have H := far_close D hδ hz hw hzF hwF hh
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity [Kpos,cpos hδ] : 0≤(2*K+68*K^2)*c δ),mul_nonneg Kpos.le (by positivity [cpos hδ] : 0≤c δ*‖z-w‖^β)]
  · have hzx : ‖xarg z‖≤4*‖z-w‖ := by linarith
    have hwx : ‖xarg w‖≤5*‖z-w‖ := by
      have H := norm_sub_le (xarg w-xarg z) (-xarg z)
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg,xarg_gap,norm_sub_rev] at H
      linarith
    have HD := (norm_sub_le (d D z) (d D w)).trans (add_le_add (far_amp D hδ hz hzF) (far_amp D hδ hw hwF))
    have HC := mul_le_mul_of_nonneg_left (add_le_add hzx hwx) (by positivity [Kpos,cpos hδ] : 0≤2*K*c δ)
    have H := mul_le_mul_of_nonneg_left hl (by positivity [Kpos,cpos hδ] : 0≤18*K*c δ)
    nlinarith [mul_nonneg (sq_nonneg K) (by positivity [cpos hδ] : 0≤c δ*‖z-w‖^β),mul_nonneg Kpos.le (by positivity [cpos hδ] : 0≤c δ*‖z-w‖^β)]
end
end KMW
