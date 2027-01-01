import Cayley
open scoped ENNReal
open Set Filter Topology
namespace KMW
noncomputable section

lemma αpos : 0<α := by norm_num [α]
lemma βpos : 0<β := by norm_num [β]
lemma βlt : β<1 := by norm_num [β]
lemma νpos : 0<νexp := by norm_num [νexp]
lemma νlt : νexp<1 := by norm_num [νexp]
lemma c_nonneg (δ : ℝ) (hδ : 0≤δ) : 0≤c δ := Real.rpow_nonneg hδ _
lemma c_le_one {δ : ℝ} (hδ : 0<δ) (hd1 : δ≤1) : c δ≤1 := Real.rpow_le_one hδ.le hd1 αpos.le
lemma rpow_small_const {q e : ℝ} (hq : 1≤q) (he : e≤1) : q^e≤q := by
  simpa using Real.rpow_le_rpow_of_exponent_le hq he
lemma linear_small {δ h : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hh : 0≤h) (hhd : h≤6*δ) :
    h≤6*c δ*h^β := by
  have H := Real.rpow_le_rpow hh hhd (by norm_num [β] : 0≤1-β)
  have he : δ^(1-β)≤c δ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num [α,β])
  calc
    h = h^(1-β)*h^β := by rw [←Real.rpow_add_of_nonneg hh (by norm_num [β]) βpos.le,show 1-β+β=1 by ring,Real.rpow_one]
    _ ≤ (6*δ)^(1-β)*h^β := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hh _)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤6) hδ.le]
      gcongr
      exact rpow_small_const (by norm_num) (by norm_num [β])
lemma linear_global {h : ℝ} (hh : 0≤h) (h2 : h≤2) : h≤2*h^β := by
  calc
    h = h^(1-β)*h^β := by rw [←Real.rpow_add_of_nonneg hh (by norm_num [β]) βpos.le,show 1-β+β=1 by ring,Real.rpow_one]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hh _)
      exact (Real.rpow_le_rpow hh h2 (by norm_num [β])).trans (rpow_small_const (by norm_num) (by norm_num [β]))
lemma near_power {δ r h : ℝ} (hδ : 0<δ) (hr : 0≤r) (hh : 0≤h) (hrδ : r≤4*δ) (hrh : r≤3*h) :
    r^νexp≤12*c δ*h^β := by
  rw [show νexp=α+β by norm_num [νexp,α,β],Real.rpow_add_of_nonneg hr αpos.le βpos.le]
  calc
    _ ≤ (4*δ)^α*(3*h)^β := mul_le_mul (Real.rpow_le_rpow hr hrδ αpos.le) (Real.rpow_le_rpow hr hrh βpos.le) (Real.rpow_nonneg hr _) (Real.rpow_nonneg (by positivity) _)
    _ = (4:ℝ)^α*(3:ℝ)^β*c δ*h^β := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) hδ.le,Real.mul_rpow (by norm_num : (0:ℝ)≤3) hh]; unfold c; ring
    _ ≤ _ := by
      have h4 : (4:ℝ)^α≤4 := rpow_small_const (by norm_num) (by norm_num [α])
      have h3 : (3:ℝ)^β≤3 := rpow_small_const (by norm_num) (by norm_num [β])
      have h43 : (4:ℝ)^α*(3:ℝ)^β≤12 := by nlinarith [mul_le_mul h4 h3 (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)≤4)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h43 (cpos hδ).le) (Real.rpow_nonneg hh _)
lemma smallgap_power {r h : ℝ} (hr : 0<r) (hh : 0<h) (hle : h≤r) :
    h*r^(β-1)≤h^β := by
  calc
    _ ≤ h*h^(β-1) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh hle (by norm_num [β])) hh.le
    _ = h^(1:ℝ)*h^(β-1) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add hh,show 1+(β-1)=β by ring]
lemma two_nu : (2:ℝ)^νexp≤2 := rpow_small_const (by norm_num) νlt.le

def B (L : ℝ) := 2*K/lowerK L
lemma Bpos {L : ℝ} (hL : 0<L) : 0<B L := div_pos (by positivity [Kpos]) (lowerK_pos hL)

variable {δ L : ℝ} (D : RegularMeasure δ L) (hδ : 0<δ) (hL : 0<L)
lemma d_eq_x_sub_v (z : ℂ) : d D z=xarg z-v D z := by unfold d g xarg; ring
lemma d_gap_v (z w : ℂ) : ‖d D z-d D w‖≤‖z-w‖+‖v D z-v D w‖ := by
  rw [d_eq_x_sub_v,d_eq_x_sub_v,show xarg z-v D z-(xarg w-v D w)=(xarg z-xarg w)-(v D z-v D w) by ring]
  exact (norm_sub_le _ _).trans (by rw [xarg_gap])
include hδ in
lemma inv_den {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) : 1/‖den D z‖≤K/2 := by
  rw [div_le_iff₀ (norm_pos_iff.mpr (den_nonzero D hδ hz hzE))]
  linarith [den_inv_bound D hδ hz hzE]
include hδ hL in
lemma ratio_x {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) (hr : rad D z≤4*δ) :
    ‖xarg z‖/‖den D z‖≤(B L/2)*(rad D z)^νexp := by
  have H := v_rad_bound D hδ hL hz hr
  rw [v,if_neg hzE,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,mul_div_assoc] at H
  unfold B
  linarith
include hδ in
lemma A_gap {z w : ℂ} (hz : z∈disk) (hw : w∈disk) (hzE : z∉D.E) (hwE : w∉D.E)
    {r : ℝ} (hr : 0<r) (h : r≤rad D z) (hh : ‖z-w‖≤r/2) :
    ‖A D z-A D w‖≤4*c δ*‖z-w‖*r^(-a-1) := by
  have H := H_gap D hz hw hzE hwE hr h hh
  unfold A
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cpos hδ).le]
  nlinarith [mul_le_mul_of_nonneg_left H (cpos hδ).le]
include hδ hL in
lemma v_near_small {z w : ℂ} (hz : z∈disk) (hw : w∈disk) (hzE : z∉D.E) (hwE : w∉D.E)
    (hzr : rad D z≤4*δ) (hwr : rad D w≤4*δ)
    (hhp : 0<‖z-w‖) (hh : ‖z-w‖≤rad D z/2) :
    ‖v D z-v D w‖≤K^2*‖z-w‖+4*(B L)^2*c δ*‖z-w‖^β := by
  let r := rad D z
  let h := ‖z-w‖
  have hr : 0<r := rad_pos D hzE
  have hrw : rad D w≤2*r := by have H := rad_add D z w; linarith
  have hwν : (rad D w)^νexp≤2*r^νexp := by
    calc
      _ ≤ (2*r)^νexp := Real.rpow_le_rpow (rad_nonneg D w) hrw νpos.le
      _ ≤ _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr.le]; exact mul_le_mul_of_nonneg_right two_nu (Real.rpow_nonneg hr.le _)
  have hv := v_variation (x:=xarg z) (y:=xarg w) (p:=A D z) (q:=A D w) (den_nonzero D hδ hz hzE) (den_nonzero D hδ hw hwE)
  change 2*xarg z/den D z-2*xarg w/den D w=_/(den D z*den D w) at hv
  have hdpos : 0<‖den D z‖*‖den D w‖ := mul_pos (norm_pos_iff.mpr (den_nonzero D hδ hz hzE)) (norm_pos_iff.mpr (den_nonzero D hδ hw hwE))
  have H1 : ‖v D z-v D w‖≤
      4*h*(1/‖den D z‖)*(1/‖den D w‖)+2*(‖xarg z‖/‖den D z‖)*(‖xarg w‖/‖den D w‖)*‖A D z-A D w‖ := by
    rw [v,if_neg hzE,v,if_neg hwE,hv,norm_div,norm_mul]
    apply (div_le_div_of_nonneg_right (norm_add_le _ _) hdpos.le).trans
    simp only [norm_mul,show ‖(4:ℂ)‖=4 by norm_num,show ‖(2:ℂ)‖=2 by norm_num,xarg_gap,norm_sub_rev (A D w) (A D z)]
    simp only [h,div_eq_mul_inv,one_mul]
    ring_nf
    exact le_rfl
  have H2 : 4*h*(1/‖den D z‖)*(1/‖den D w‖)≤K^2*h := by
    calc
      _ ≤ 4*h*(K/2)*(K/2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (inv_den D hδ hz hzE) (by positivity)) (inv_den D hδ hw hwE) (by positivity) (by positivity [Kpos])
      _ = _ := by ring
  have H3 : 2*(‖xarg z‖/‖den D z‖)*(‖xarg w‖/‖den D w‖)*‖A D z-A D w‖≤4*(B L)^2*c δ*h^β := by
    calc
      _ ≤ 2*(B L/2*r^νexp)*(B L/2*(2*r^νexp))*(4*c δ*h*r^(-a-1)) := by
        have h1 := ratio_x D hδ hL hz hzE hzr
        have h2 := (ratio_x D hδ hL hw hwE hwr).trans (mul_le_mul_of_nonneg_left hwν (by positivity [Bpos hL]))
        have h3 := A_gap D hδ hz hw hzE hwE hr le_rfl hh
        have H := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤2)) h2 (by positivity) (by positivity [Bpos hL])
        exact mul_le_mul H h3 (norm_nonneg _) (by positivity [Bpos hL])
      _ = 4*(B L)^2*c δ*(h*r^(β-1)) := by
        rw [show β-1=νexp+νexp+(-a-1) by norm_num [β,νexp,a],Real.rpow_add hr,Real.rpow_add hr]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (smallgap_power hr hhp (by linarith)) (by positivity [cpos hδ])
  exact H1.trans (add_le_add H2 H3)
include hδ hL in
theorem near_holder (hδ1 : δ≤1) {z w : ℂ} (hz : z∈disk) (hw : w∈disk)
    (hzN : ‖z-1‖≤3*δ) (hwN : ‖w-1‖≤3*δ) :
    ‖d D z-d D w‖≤(6+6*K^2+4*(B L)^2+24*B L)*c δ*‖z-w‖^β := by
  let h := ‖z-w‖
  have hhd : h≤6*δ := by
    have H := norm_sub_le (z-1) (w-1)
    rw [show z-1-(w-1)=z-w by ring] at H
    linarith
  have hlin := linear_small hδ hδ1 (norm_nonneg (z-w)) hhd
  change h≤6*c δ*h^β at hlin
  have hzr := rad_near D hzN
  have hwr := rad_near D hwN
  by_cases hh0 : h=0
  · have he : z=w := sub_eq_zero.mp (norm_eq_zero.mp hh0)
    subst w
    simp [Real.zero_rpow βpos.ne']
  by_cases hsmall : h≤rad D z/2
  · have hp : 0<h := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)
    have hzE : z∉D.E := by intro he; rw [rad_eq_zero D he] at hsmall; linarith
    have hwE : w∉D.E := by
      intro he
      have hh := rad_le D (z:=z) he
      linarith
    have H := v_near_small D hδ hL hz hw hzE hwE hzr hwr hp hsmall
    change ‖v D z-v D w‖≤K^2*h+4*(B L)^2*c δ*h^β at H
    have H₂ := d_gap_v D z w
    change ‖d D z-d D w‖≤h+‖v D z-v D w‖ at H₂
    have hc : 0≤c δ* h^β := mul_nonneg (cpos hδ).le (Real.rpow_nonneg (norm_nonneg _) _)
    change ‖d D z-d D w‖≤(6+6*K^2+4*(B L)^2+24*B L)*c δ*h^β
    have hh := mul_le_mul_of_nonneg_left hlin (sq_nonneg K)
    nlinarith [mul_nonneg (Bpos hL).le hc]
  · have hsbig := lt_of_not_ge hsmall
    have hp : 0≤h := norm_nonneg _
    have hzH : rad D z≤3*h := by linarith
    have hwH : rad D w≤3*h := by have H := rad_add D z w; linarith
    have Hz := (v_rad_bound D hδ hL hz hzr).trans (mul_le_mul_of_nonneg_left (near_power hδ (rad_nonneg D z) (norm_nonneg _) hzr hzH) (Bpos hL).le)
    have Hw := (v_rad_bound D hδ hL hw hwr).trans (mul_le_mul_of_nonneg_left (near_power hδ (rad_nonneg D w) (norm_nonneg _) hwr hwH) (Bpos hL).le)
    change ‖v D z‖≤B L*(12*c δ*h^β) at Hz
    change ‖v D w‖≤B L*(12*c δ*h^β) at Hw
    have HH := (norm_sub_le (v D z) (v D w)).trans (add_le_add Hz Hw)
    have H₂ := d_gap_v D z w
    change ‖d D z-d D w‖≤h+‖v D z-v D w‖ at H₂
    have hc : 0≤c δ*h^β := mul_nonneg (cpos hδ).le (Real.rpow_nonneg (norm_nonneg _) _)
    change ‖d D z-d D w‖≤(6+6*K^2+4*(B L)^2+24*B L)*c δ*h^β
    nlinarith [mul_nonneg (sq_nonneg K) hc,mul_nonneg (sq_nonneg (B L)) hc]
end
end KMW
