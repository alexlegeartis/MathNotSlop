import LargeParameters
namespace BN
open Polynomial Set

theorem large_P_lower (n : Nat) (hn : 100000≤n) :
    (1325/10000:ℝ)*(n:ℝ)^2 < |(P n (aN n)).derivative.eval (leftN n)| := by
  let a := aN n
  let t := tN n
  let d := dN n
  let r := rN n
  let y := |(P n a).derivative.eval (leftN n)|
  have Hθ := θN_ev n hn
  have ha := aN_bounds n hn
  have hD : 0<d := (dN_bounds n hn).1
  have hax : a+Real.cos (θN n)≤0 := by
    rw [Hθ.2.2.2,leftN]
    have ht := tN_bounds n hn
    have H := (one_sub_cos_small t ht.1.le ht.2).2
    have H' := mul_le_mul_of_nonneg_right ht.2 ht.1.le
    change 1-t-Real.cos t≤0
    nlinarith
  have hD' : 0<(D a).eval (Real.cos (θN n)) := by rwa [Hθ.2.2.2]
  have H := endpoint_slope_lower n (by omega) a (θN n) ha.1 ha.2.le Hθ.1 Hθ.2.1 Hθ.2.2.1 hax hD'
  rw [Hθ.2.2.2] at H
  change (n:ℝ)*(1-a^2)*d-(1-a^2)^2≤(1+err n a)*y*d^2 at H
  have hn' : 0<(n:ℝ) := by positivity
  have hr : r*((n:ℝ)*d)=1-a^2 := by
    change ((1-a^2)/((n:ℝ)*d))*((n:ℝ)*d)=_
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos hn' hD))
  rw [←hr,show (n:ℝ)*(r*((n:ℝ)*d))*d-(r*((n:ℝ)*d))^2 =
      r*(1-r)*(n:ℝ)^2*d^2 by ring] at H
  have H' := le_of_mul_le_mul_right H (pow_pos hD 2)
  have hrb := rN_bounds n hn
  have hrl : (158/1000:ℝ)≤r := hrb.1
  have hru : r≤(160/1000:ℝ) := hrb.2
  have hprod : (158/1000:ℝ)*(840/1000)≤r*(1-r) :=
    mul_le_mul hrl (by linarith) (by norm_num) (by linarith)
  have hl := mul_le_mul_of_nonneg_right hprod (sq_nonneg (n:ℝ))
  have he : err n a≤(1/1000:ℝ) := errN_small n hn
  have he' : 0≤1+err n a := by linarith [err_nonneg n a ha.1]
  by_contra! hbad
  change y≤(1325/10000:ℝ)*(n:ℝ)^2 at hbad
  have hu : (1+err n a)*y ≤ (1001/1000:ℝ)*((1325/10000:ℝ)*(n:ℝ)^2) :=
    mul_le_mul (by linarith) hbad (abs_nonneg _) (by norm_num)
  nlinarith [sq_pos_of_pos hn']

theorem cos_four_thirds : (1/6:ℝ)<Real.cos (4/3) := by
  have H := Real.one_sub_sq_div_two_le_cos (x:=(2/3:ℝ))
  have h' : (7/9:ℝ)≤Real.cos (2/3) := by norm_num at H ⊢; linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7/9) h' 2
  rw [show (4/3:ℝ)=2*(2/3) by norm_num,Real.cos_two_mul]
  nlinarith

theorem sin_quot_bound (u : ℝ) (hu : u∈Icc 0 Real.pi) :
    Real.sin u≤(1315/10000:ℝ)*(c+u) := by
  by_cases h : 4/3≤u
  · have H := Real.sin_le_one u
    linarith [c_bounds.1]
  · have h' : u≤(4/3:ℝ) := le_of_lt (lt_of_not_ge h)
    let f : ℝ→ℝ := fun x => Real.sin x-x/6
    have hd (x : ℝ) : HasDerivAt f (Real.cos x-1/6) x := by
      exact (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).div_const 6)
    have hmono : MonotoneOn f (Icc 0 (4/3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact (fun x hx=> (hd x).continuousAt.continuousWithinAt)
      · exact (fun x hx => (hd x).differentiableAt.differentiableWithinAt)
      · intro x hx
        rw [(hd x).deriv]
        have hx' := interior_subset hx
        have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hx'.1 (by linarith [Real.pi_gt_three]) hx'.2
        linarith [cos_four_thirds]
    have H := hmono ⟨hu.1,h'⟩ (show (4/3:ℝ)∈Icc 0 (4/3) by constructor <;> norm_num) h'
    change Real.sin u-u/6≤Real.sin (4/3)-(4/3)/6 at H
    linarith [Real.sin_le_one (4/3),c_bounds.1]

theorem angleN_bounds (n : Nat) (hn : 100000≤n) :
    0<tN n ∧ tN n<3*Real.pi/(n:ℝ) ∧ 3*Real.pi/(n:ℝ)≤(1/10000:ℝ) ∧
       3*Real.pi/(n:ℝ)<Real.pi := by
  have hn' : (100000:ℝ)≤n := by exact_mod_cast hn
  have hnp : (0:ℝ)<n := by linarith
  refine ⟨(tN_bounds n hn).1,?_,?_,?_⟩
  · unfold tN c
    exact (div_lt_div_iff_of_pos_right hnp).mpr (by linarith [Real.pi_pos])
  · apply (div_le_iff₀ hnp).mpr
    linarith [Real.pi_lt_d2]
  · apply (div_lt_iff₀ hnp).mpr
    have H := mul_le_mul_of_nonneg_left hn' Real.pi_pos.le
    linarith [Real.pi_pos]

theorem leftN_lt_rightN (n : Nat) (hn : 100000≤n) : leftN n<rightN n := by
  have hb := angleN_bounds n hn
  unfold leftN rightN
  apply neg_lt_neg
  exact Real.strictAntiOn_cos ⟨hb.1.le,(hb.2.1.trans hb.2.2.2).le⟩ ⟨(hb.1.trans hb.2.1).le,hb.2.2.2.le⟩ hb.2.1

theorem leftN_unit (n : Nat) : leftN n∈Icc (-1:ℝ) 1 := by
  unfold leftN
  exact ⟨by linarith [Real.cos_le_one (tN n)],by linarith [Real.neg_one_le_cos (tN n)]⟩

theorem rightN_unit (n : Nat) : rightN n∈Icc (-1:ℝ) 1 := by
  unfold rightN
  exact ⟨by linarith [Real.cos_le_one (3*Real.pi/n)],by linarith [Real.neg_one_le_cos (3*Real.pi/n)]⟩

theorem large_T_upper (n : Nat) (hn : 100000≤n) (x : ℝ) (hx : x∈Icc (leftN n) (rightN n)) :
    |(T n).derivative.eval x|≤(132/1000:ℝ)*(n:ℝ)^2 := by
  let t := Real.arccos (-x)
  have hL : (-1:ℝ)≤x := (leftN_unit n).1.trans hx.1
  have hR : x≤(1:ℝ) := hx.2.trans (rightN_unit n).2
  have htcos : Real.cos t= -x := Real.cos_arccos (by linarith) (by linarith)
  have hb := angleN_bounds n hn
  have htlo : tN n≤t := by
    have H : -x≤Real.cos (tN n) := by have H := hx.1; unfold leftN at H; linarith
    have H' := Real.arccos_le_arccos H
    rw [Real.arccos_cos hb.1.le (hb.2.1.trans hb.2.2.2).le] at H'
    exact H'
  have hthi : t≤3*Real.pi/(n:ℝ) := by
    have H : Real.cos (3*Real.pi/(n:ℝ))≤ -x := by have H := hx.2; unfold rightN at H; linarith
    have H' := Real.arccos_le_arccos H
    rw [Real.arccos_cos (hb.1.trans hb.2.1).le hb.2.2.2.le] at H'
    exact H'
  have ht0 : 0<t := hb.1.trans_le htlo
  have ht1 : t≤(1/10000:ℝ) := hthi.trans hb.2.2.1
  have htπ : t<Real.pi := hthi.trans_lt hb.2.2.2
  have hnp : (0:ℝ)<n := by positivity
  let u := (n:ℝ)*t-c
  have hu0 : 0≤u := by
    have H := mul_le_mul_of_nonneg_left htlo hnp.le
    rw [n_tN n hn] at H
    exact sub_nonneg.mpr H
  have huπ : u≤Real.pi := by
    have H := mul_le_mul_of_nonneg_left hthi hnp.le
    rw [mul_div_cancel₀ _ (ne_of_gt hnp)] at H
    unfold u c; linarith
  have hs : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have he : Real.cos (Real.pi-t)=x := by rw [Real.cos_pi_sub,htcos,neg_neg]
  have H := T_deriv_sin n (Real.pi-t)
  rw [he,Real.sin_pi_sub,mul_sub,Real.sin_nat_mul_pi_sub] at H
  have H' := congrArg abs H
  rw [abs_mul,abs_of_pos hs,abs_mul,abs_of_pos hnp,abs_neg,abs_mul,←signN,signN_abs,one_mul] at H'
  have hns : (n:ℝ)*t=c+u := by unfold u; ring
  rw [hns,c,Real.sin_add,Real.sin_two_pi,Real.cos_two_pi,zero_mul,one_mul,zero_add] at H'
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 huπ)] at H'
  have Hsin := sin_quot_bound u ⟨hu0,huπ⟩
  have hS := sin_small t ht0.le ht1
  have hbound : Real.sin u≤(132/1000:ℝ)*(n:ℝ)*Real.sin t := by
    have Hs := mul_le_mul_of_nonneg_left hS hnp.le
    have Ht : (0:ℝ)≤(n:ℝ)*t := by positivity
    rw [←hns] at Hsin
    nlinarith
  apply le_of_mul_le_mul_right ?_ hs
  rw [H']
  have Hm := mul_le_mul_of_nonneg_left hbound hnp.le
  convert Hm using 1 <;> ring

#print axioms large_P_lower
#print axioms large_T_upper
end BN
