import Order
import Endpoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

theorem lowerG_bounds {t:ℝ} (ht:0<t) (hu:t<1) : M 0 t<lowerG t ∧ lowerG t<1 := by
  let u:=Real.arcsin t
  have hu0 : 0<u := Real.arcsin_pos.2 ht
  have hu1 : u<Real.pi/2 := Real.arcsin_lt_pi_div_two.2 hu
  have hs : Real.sin u=t := Real.sin_arcsin (by linarith) hu.le
  have hc : Real.cos u=√(1-t^2) := Real.cos_arcsin t
  let v:=u/2
  have hv : 0<v := by dsimp [v]; positivity
  have hv' : v<Real.pi/2 := by dsimp [v]; linarith
  have hcv : 0<Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hv'⟩
  have htan := Real.lt_tan hv hv'
  rw [Real.tan_eq_sin_div_cos] at htan
  have hmul := (lt_div_iff₀ hcv).1 htan
  have he : 2*Real.sin u>u*(1+Real.cos u) := by
    have hmult := mul_lt_mul_of_pos_right hmul (show 0<4*Real.cos v by positivity)
    have heq : u=2*v := by dsimp [v]; ring
    have hsin := Real.sin_two_mul v
    have hcos := Real.cos_two_mul v
    rw [←heq] at hsin hcos
    have htr := Real.sin_sq_add_cos_sq v
    dsimp [v] at hmult
    nlinarith [mul_lt_mul_of_pos_left hmult (show (0:ℝ)<1 by norm_num)]
  constructor
  · rw [M,if_pos rfl,lowerG,P_eq ht,←hc]
    change Real.cos u<2*(t/u)-1
    have hh := (lt_div_iff₀ hu0).2 (show (Real.cos u+1)*u<2*Real.sin u by linarith [he])
    rw [hs] at hh
    rw [←mul_div_assoc]
    linarith
  · unfold lowerG
    rw [P_eq ht]
    change 2*(t/u)-1<1
    have h := (div_lt_iff₀ hu0).2 (show Real.sin u<1*u by simpa using Real.sin_lt hu0)
    rw [hs] at h
    linarith

theorem arcsin_half : Real.arcsin (1/2)=Real.pi/6 := by
  rw [←Real.sin_pi_div_six,Real.arcsin_sin] <;> linarith [Real.pi_pos]

theorem anchor : lowerG (1/2)<M (1/3) (1/2) := by
  have hp := Real.pi_gt_d4
  have hg : lowerG (1/2)<(91022/100000:ℝ) := by
    rw [lowerG,P_eq (by norm_num : (0:ℝ)<1/2),arcsin_half]
    have H : 6/Real.pi<(191022/100000:ℝ) := (div_lt_iff₀ Real.pi_pos).2 (by linarith)
    field_simp [Real.pi_ne_zero] at H ⊢
    linarith
  have hroot (x:ℝ) (hx:0<x) : (x^(1/3:ℝ))^3=x := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    norm_num
  have h1 : (11447/10000:ℝ)<(3/2:ℝ)^(1/3:ℝ) := by
    have h := hroot (3/2) (by norm_num)
    by_contra! hge
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3/2) _) hge (3:ℕ)
    rw [h] at hpow; norm_num at hpow
  have h2 : (7937/10000:ℝ)<(1/2:ℝ)^(1/3:ℝ) := by
    have h := hroot (1/2) (by norm_num)
    by_contra! hge
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/2) _) hge (3:ℕ)
    rw [h] at hpow; norm_num at hpow
  have hb : (19384/20000:ℝ)<B (1/3) (1/2) := by
    unfold B
    rw [show (1:ℝ)+1/2=3/2 by norm_num,show (1:ℝ)-1/2=1/2 by norm_num]
    linarith
  have hM : (9103/10000:ℝ)<M (1/3) (1/2) := by
    rw [M,if_neg (by norm_num : (1/3:ℝ)≠0),show (1:ℝ)/(1/3)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    have hh := pow_lt_pow_left₀ hb (by norm_num : (0:ℝ)≤19384/20000) (by norm_num : (3:ℕ)≠0)
    exact (by norm_num : (9103/10000:ℝ)<(19384/20000)^3).trans hh
  exact hg.trans (lt_trans (by norm_num) hM)

theorem lowerG_cont {t:ℝ} (ht:0<t) (hu:t<1) : ContinuousAt lowerG t := by
  have H : ContinuousAt (fun t:ℝ => t/Real.arcsin t) t := continuousAt_id.div Real.continuous_arcsin.continuousAt (Real.arcsin_pos.2 ht).ne'
  have he : P =ᶠ[𝓝 t] fun t=>t/Real.arcsin t := by filter_upwards [eventually_ne_nhds ht.ne'] with z hz; simp [P,hz]
  unfold lowerG; exact (continuousAt_const.mul (H.congr he.symm)).sub continuousAt_const

theorem unique_order {t:ℝ} (ht:0<t) (hu:t<1) : ∃! r:ℝ, r∈Ioo 0 1 ∧ M r t=lowerG t := by
  have h := lowerG_bounds ht hu
  have h1 : lowerG t<M 1 t := by rw [M_one]; exact h.2
  have H := intermediate_value_Icc (a:=(0:ℝ)) (b:=1) (by norm_num) (M_order_cont ht hu).continuousOn
  obtain ⟨r,hr,he⟩ := H (show lowerG t∈Icc (M 0 t) (M 1 t) from ⟨h.1.le,h1.le⟩)
  have hr0 : 0<r := lt_of_le_of_ne hr.1 (by intro h0; rw [←h0] at he; exact h.1.ne he)
  have hr1 : r<1 := lt_of_le_of_ne hr.2 (by intro h1'; rw [h1'] at he; exact h1.ne he.symm)
  refine ⟨r,⟨⟨hr0,hr1⟩,he⟩,?_⟩
  intro s hs
  exact (M_order_strict ht hu).injective (hs.2.trans he.symm)

def sOrder (t:ℝ) : ℝ := if h : t∈Ioo 0 1 then Classical.choose (ExistsUnique.exists (unique_order h.1 h.2)) else 0

theorem s_spec {t:ℝ} (ht:t∈Ioo 0 1) : sOrder t∈Ioo 0 1 ∧ M (sOrder t) t=lowerG t := by
  unfold sOrder; rw [dif_pos ht]
  exact Classical.choose_spec (ExistsUnique.exists (unique_order ht.1 ht.2))

theorem s_eq_of_eq {t r:ℝ} (ht:t∈Ioo 0 1) (h:M r t=lowerG t) : r=sOrder t :=
  (M_order_strict ht.1 ht.2).injective (h.trans (s_spec ht).2.symm)

theorem s_cont {t:ℝ} (ht:t∈Ioo 0 1) : ContinuousAt sOrder t := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have H : M a t<lowerG t := by rw [←(s_spec ht).2]; exact M_order_strict ht.1 ht.2 ha
    have he : ∀ᶠ z in 𝓝 t, M a z<lowerG z := (M_cont_t a (by linarith [ht.1]) ht.2).tendsto.eventually_lt (lowerG_cont ht.1 ht.2).tendsto H
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,he] with z hz h
    rw [←(s_spec hz).2] at h
    exact (M_order_strict hz.1 hz.2).lt_iff_lt.1 h
  · intro b hb
    have H : lowerG t<M b t := by rw [←(s_spec ht).2]; exact M_order_strict ht.1 ht.2 hb
    have he : ∀ᶠ z in 𝓝 t, lowerG z<M b z := (lowerG_cont ht.1 ht.2).tendsto.eventually_lt (M_cont_t b (by linarith [ht.1]) ht.2).tendsto H
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,he] with z hz h
    rw [←(s_spec hz).2] at h
    exact (M_order_strict hz.1 hz.2).lt_iff_lt.1 h

theorem s_anchor : sOrder (1/2)<1/3 := by
  have ht : (1/2:ℝ)∈Ioo 0 1 := by norm_num
  have H := anchor
  rw [←(s_spec ht).2] at H
  exact (M_order_strict ht.1 ht.2).lt_iff_lt.1 H

end
end Seiffert
