import HSeries
import IntegralModel
open Set Filter Topology MeasureTheory
namespace GuoQi
noncomputable section
set_option backward.isDefEq.respectTransparency false

def J (x v : ℝ) : ℝ := (H (x*v)-H x)/(x*v^3)

def primitive (x v : ℝ) : ℝ := -x*R 2 (x*v)+x^2*R 3 x/(v^2)

lemma J_eq {x v : ℝ} (hx : 0<x) (hv : 0<v) :
    J x v = 2*x^2*R 3 (x*v)-2*x^2*R 3 x/(v^3) := by
  unfold J H; field_simp [hx.ne',hv.ne'] <;> ring

lemma dPrim {x v : ℝ} (hx : 0<x) (hv : 0<v) : HasDerivAt (primitive x) (J x v) v := by
  have A := ((dR (by decide : 1<2) (x:=x*v) (by nlinarith [mul_pos hx hv])).comp v ((hasDerivAt_id' v).const_mul x)).const_mul (-x)
  have B := (hasDerivAt_const v (x^2*R 3 x)).div ((hasDerivAt_id' v).pow 2) (pow_ne_zero _ hv.ne')
  have E := A.add B
  simp only [Nat.cast_ofNat,Nat.reduceSub,Nat.reduceAdd,pow_one,mul_one,zero_mul,zero_sub] at E
  have E' : HasDerivAt (primitive x) (-x*(-(2:ℝ)*R 3 (x*v)*x) + -(x^2*R 3 x*(2*v))/(v^2)^2) v := E
  rw [J_eq hx hv]
  convert E' using 1 <;> field_simp [hv.ne'] <;> ring

lemma H_cont : ContinuousOn H (Ioi 0) := by
  intro t ht
  exact (((continuousAt_const.mul (continuousAt_id.pow 3)).mul (dR (by decide : 1<3) (by linarith [show 0<t from ht])).continuousAt)).continuousWithinAt

lemma J_cont {x : ℝ} (hx : 0<x) : ContinuousOn (J x) (Ioi 0) := by
  intro v hv
  have hv' : 0<v := hv
  have Hx : ContinuousAt H (x*v) := (H_cont _ (mul_pos hx hv')).continuousAt (Ioi_mem_nhds (mul_pos hx hv'))
  unfold J
  apply ContinuousAt.continuousWithinAt
  exact ((Hx.comp (continuousAt_const.mul continuousAt_id)).sub continuousAt_const).div
    (continuousAt_const.mul (continuousAt_id.pow 3)) (by positivity)

lemma h1_integral {x : ℝ} (hx : 1<x) : h1 x = 2*(∫ v in 1..x, J x v) := by
  have hx0 : 0<x := by linarith
  have hC : ContinuousOn (J x) (Icc 1 x) := (J_cont hx0).mono (fun v hv => (show (0:ℝ)<1 by norm_num).trans_le hv.1)
  have hI : IntervalIntegrable (J x) volume 1 x := hC.intervalIntegrable_of_Icc hx.le
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive x) (f' := J x)
    (a:=1) (b:=x) (fun v hv => dPrim hx0 (by rw [uIcc_of_le hx.le] at hv; linarith [hv.1])) hI
  rw [E]
  unfold primitive h1
  simp only [mul_one,one_pow,div_one,pow_two]
  field_simp [hx0.ne'] <;> ring

lemma J_mono (hc : ConvexOn ℝ (Ioi 0) H) {x y v : ℝ} (hx : 0<x) (hxy : x<y) (hv : 1≤v) : J x v ≤ J y v := by
  by_cases hv1 : v=1
  · simp [hv1,J]
  have hv' : 1<v := lt_of_le_of_ne hv (Ne.symm hv1)
  have hy : 0<y := hx.trans hxy
  have hxv : x<x*v := by nlinarith
  have hyv : y<y*v := by nlinarith
  have hxyv : x*v<y*v := mul_lt_mul_of_pos_right hxy (by linarith)
  have P := (hc.secant_mono_aux2 hx (show y*v>0 by positivity) hxv hxyv).trans
    (hc.secant_mono_aux3 hx (show y*v>0 by positivity) hxy hyv)
  have hxden : 0 < x*v-x := sub_pos.mpr hxv
  have hyden : 0 < y*v-y := sub_pos.mpr hyv
  have e1 : J x v = ((H (x*v)-H x)/(x*v-x))*((v-1)/v^3) := by
    unfold J; field_simp [hx.ne', (show v≠0 by linarith), hxden.ne'] <;> ring
  have e2 : J y v = ((H (y*v)-H y)/(y*v-y))*((v-1)/v^3) := by
    unfold J; field_simp [hy.ne', (show v≠0 by linarith), hyden.ne'] <;> ring
  rw [e1,e2]
  exact mul_le_mul_of_nonneg_right P (by positivity)

lemma J_pos (hm : StrictMonoOn H (Ioi 0)) {x v : ℝ} (hx : 0<x) (hv : 1<v) : 0<J x v :=
  div_pos (sub_pos.mpr (hm hx (show 0<x*v by positivity) (by nlinarith))) (by positivity)

lemma h1_growth (hm : StrictMonoOn H (Ioi 0)) (hc : ConvexOn ℝ (Ioi 0) H)
    {x y : ℝ} (hx : 1<x) (hxy : x<y) (hyy : y≤x+1) :
    2*((H (x*x)-H x)/(x*(x+1)^3))*(y-x) ≤ h1 y-h1 x := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  let C := (H (x*x)-H x)/(x*(x+1)^3)
  have hc0 : 0<C := div_pos (sub_pos.mpr (hm hx0 (show 0<x*x by positivity) (by nlinarith))) (by positivity)
  have ix : IntervalIntegrable (J x) volume 1 x := ((J_cont hx0).mono (show Icc 1 x ⊆ Ioi 0 from fun z hz => (show (0:ℝ)<1 by norm_num).trans_le hz.1)).intervalIntegrable_of_Icc hx.le
  have iy1 : IntervalIntegrable (J y) volume 1 x := ((J_cont hy0).mono (show Icc 1 x ⊆ Ioi 0 from fun z hz => (show (0:ℝ)<1 by norm_num).trans_le hz.1)).intervalIntegrable_of_Icc hx.le
  have iy2 : IntervalIntegrable (J y) volume x y := ((J_cont hy0).mono (show Icc x y ⊆ Ioi 0 from fun z hz => hx0.trans_le hz.1)).intervalIntegrable_of_Icc hxy.le
  have a := intervalIntegral.integral_mono_on hx.le ix iy1 (fun v hv => J_mono hc hx0 hxy hv.1)
  have b : (y-x)*C ≤ ∫ v in x..y, J y v := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hxy.le (intervalIntegrable_const) iy2
    intro v hv
    apply le_trans ?_ (J_mono hc hx0 hxy (hx.le.trans hv.1))
    have vv : 0<v := hx0.trans_le hv.1
    have hl := hm.monotoneOn (show 0<x*x by positivity) (show 0<x*v by positivity) (mul_le_mul_of_nonneg_left hv.1 hx0.le)
    unfold J C
    calc
      _ ≤ (H (x*x)-H x)/(x*v^3) := by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr (hm.monotoneOn hx0 (show 0<x*x by positivity) (by nlinarith))) (by positivity)
        gcongr; exact hv.2.trans hyy
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_right hl _) (by positivity)
  rw [h1_integral hx,h1_integral (hx.trans hxy),← intervalIntegral.integral_add_adjacent_intervals iy1 iy2]
  linarith

lemma h2_pos (hm : StrictMonoOn H (Ioi 0)) (hc : ConvexOn ℝ (Ioi 0) H)
    {x : ℝ} (hx : 1<x) : 0<h2 x := by
  let C := (H (x*x)-H x)/(x*(x+1)^3)
  have h0 : 0<x := by linarith
  have hp : 0<C := div_pos (sub_pos.mpr (hm h0 (show 0<x*x by positivity) (by nlinarith))) (by positivity)
  have ht := (dh1 (x:=x) (by linarith)).tendsto_slope_zero_right
  have he : ∀ᶠ t : ℝ in 𝓝[>]0, 2*C ≤ (t:ℝ)⁻¹*(h1 (x+t)-h1 x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t h0t ht1
    have h0t' : 0<t := h0t
    have E := h1_growth hm hc hx (show x<x+t by linarith) (show x+t≤x+1 by linarith [show t < 1 from ht1])
    rw [← div_eq_inv_mul,le_div_iff₀ h0t']
    simpa [C] using E
  simp only [smul_eq_mul] at ht
  have E := ge_of_tendsto ht he
  linarith
end
end GuoQi
