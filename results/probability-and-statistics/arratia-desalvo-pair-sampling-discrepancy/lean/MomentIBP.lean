import MomentBase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PairSampling

lemma expPow_limit (j:ℕ) {r:ℝ} (hr:0<r) : Tendsto (fun t:ℝ=>t^j*Real.exp (-r*t)) atTop (𝓝 0) := by
  have H:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp (tendsto_id.const_mul_atTop hr)).div_const (r^j)
  simp only [zero_div] at H
  apply H.congr; intro t
  change (r*t)^j*Real.exp (-(r*t))/r^j=_
  rw [mul_pow]; field_simp [hr.ne'] <;> ring
lemma momentFn_limit (B:Base) (j:ℕ) {r:ℝ} (hr:0<r) : Tendsto (momentFn B j r) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (expPow_limit j hr)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht; exact (momentFn_pos B j r ht).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold momentFn; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg ht.le _) (B.le_one t ht.le)) (Real.exp_pos _).le

def slopeFn (B:Base) (r t:ℝ) : ℝ := r+B.g t
def slopeMomentFn (B:Base) (j:ℕ) (r t:ℝ) : ℝ := slopeFn B r t * momentFn B j r t
lemma slopeMoment_int (B:Base) (j:ℕ) {r:ℝ} (hr:0<r) : IntegrableOn (slopeMomentFn B j r) (Ioi 0) := by
  obtain ⟨K,hK,hKb⟩:=B.linearBound
  have m1:=moment_int B j hr
  have m2:=moment_int B (j+1) hr
  have H : IntegrableOn (fun t=>(r+K)*momentFn B j r t+K*momentFn B (j+1) r t) (Ioi 0) := (m1.const_mul (r+K)).add (m2.const_mul K)
  have hm:Measurable (slopeMomentFn B j r):=by
    unfold slopeMomentFn slopeFn; exact (measurable_const.add B.gmeas).mul (momentFn_cont B j r).measurable
  apply H.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  have hnon:0≤slopeFn B r t:=by unfold slopeFn; linarith [B.gnonneg t ht.le]
  change ‖slopeFn B r t * momentFn B j r t‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hnon (momentFn_pos B j r ht).le)]
  unfold slopeFn
  have H' := mul_le_mul_of_nonneg_right (show r+B.g t≤r+K*(1+t) by linarith [hKb t ht.le]) (momentFn_pos B j r ht).le
  have he:momentFn B (j+1) r t=t*momentFn B j r t:=by unfold momentFn; rw [pow_succ]; ring
  rw [he]; linarith
lemma momentFn_t_deriv (B:Base) (j:ℕ) (r:ℝ) {t:ℝ} (ht:0≤t) :
    HasDerivAt (momentFn B (j+1) r) (((j:ℝ)+1)*momentFn B j r t-slopeMomentFn B (j+1) r t) t := by
  have H := (((hasDerivAt_id t).pow (j+1)).mul (B.deriv t ht)).mul (((hasDerivAt_id t).const_mul (-r)).exp)
  simp only [Nat.cast_succ,Nat.add_sub_cancel,id_eq,mul_one,Pi.pow_apply,Pi.mul_apply] at H
  have he : ((j:ℝ)+1)*momentFn B j r t-slopeMomentFn B (j+1) r t =
      (((j:ℝ)+1)*t^j*B.f t+t^(j+1)*(-B.g t*B.f t))*Real.exp (-r*t)+t^(j+1)*B.f t*(Real.exp (-r*t)*(-r)) := by
    unfold slopeMomentFn slopeFn momentFn; ring
  rw [he]; exact H
lemma moment_ibp (B:Base) (j:ℕ) {r:ℝ} (hr:0<r) :
    (∫ t in Ioi (0:ℝ),slopeMomentFn B (j+1) r t)=((j:ℝ)+1)*moment B j r := by
  have H := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht=>momentFn_t_deriv B j r ht)
    (((moment_int B j hr).const_mul ((j:ℝ)+1)).sub (slopeMoment_int B (j+1) hr))
    (momentFn_limit B (j+1) hr)
  have hzero : momentFn B (j+1) r 0=0:=by simp [momentFn,pow_succ]
  rw [hzero,sub_zero,integral_sub ((moment_int B j hr).const_mul ((j:ℝ)+1)) (slopeMoment_int B (j+1) hr),integral_const_mul] at H
  unfold moment; linarith

lemma variance_bound (B:Base) {r:ℝ} (hr:0<r) :
    moment B 4 r/moment B 2 r-(moment B 3 r/moment B 2 r)^2 ≤ (moment B 3 r/moment B 2 r)^2/3 := by
  let a:=moment B 2 r; let b:=moment B 3 r; let d:=moment B 4 r
  have ha:0<a:=moment_pos B 2 hr
  have hb:0<b:=moment_pos B 3 hr
  have hd:0<d:=moment_pos B 4 hr
  let c:=d/b
  have hc:0<c:=div_pos hd hb
  let v:=slopeFn B r c
  have Hnon : ∀ᵐ t∂(volume.restrict (Ioi (0:ℝ))), 0≤(slopeMomentFn B 4 r t-c*slopeMomentFn B 3 r t)-v*(momentFn B 4 r t-c*momentFn B 3 r t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    have H : 0≤(t-c)*(slopeFn B r t-v) := by
      rcases le_total t c with l|l
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr (by dsimp [v,slopeFn]; linarith [B.gmono ht.le hc.le l]))
      · exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (by dsimp [v,slopeFn]; linarith [B.gmono hc.le ht.le l]))
    have he:momentFn B 4 r t=t*momentFn B 3 r t:=by unfold momentFn; ring
    have he' : (slopeMomentFn B 4 r t-c*slopeMomentFn B 3 r t)-v*(momentFn B 4 r t-c*momentFn B 3 r t)=((t-c)*(slopeFn B r t-v))*momentFn B 3 r t := by unfold slopeMomentFn; rw [he]; ring
    rw [he']; exact mul_nonneg H (momentFn_pos B 3 r ht).le
  have H:=integral_nonneg_of_ae Hnon
  have i1 : IntegrableOn (fun t=>slopeMomentFn B 4 r t-c*slopeMomentFn B 3 r t) (Ioi 0):=(slopeMoment_int B 4 hr).sub ((slopeMoment_int B 3 hr).const_mul c)
  have i2 : IntegrableOn (fun t=>momentFn B 4 r t-c*momentFn B 3 r t) (Ioi 0):=(moment_int B 4 hr).sub ((moment_int B 3 hr).const_mul c)
  have e1 : (∫ t in Ioi (0:ℝ), (slopeMomentFn B 4 r t-c*slopeMomentFn B 3 r t)-v*(momentFn B 4 r t-c*momentFn B 3 r t)) =
      (∫ t in Ioi (0:ℝ), slopeMomentFn B 4 r t-c*slopeMomentFn B 3 r t)-(∫ t in Ioi (0:ℝ),v*(momentFn B 4 r t-c*momentFn B 3 r t)) := integral_sub i1 (i2.const_mul v)
  rw [e1,integral_sub (slopeMoment_int B 4 hr) ((slopeMoment_int B 3 hr).const_mul c),integral_const_mul,
    integral_const_mul,integral_sub (moment_int B 4 hr) ((moment_int B 3 hr).const_mul c),integral_const_mul,
    moment_ibp B 3 hr,moment_ibp B 2 hr] at H
  change 0≤(3+1:ℝ)*b-c*((2+1:ℝ)*a)-v*(d-c*b) at H
  have he:d-c*b=0:=by unfold c; field_simp [hb.ne'] <;> ring
  rw [he,mul_zero,sub_zero] at H
  have H' := mul_le_mul_of_nonneg_right (show c*(3*a)≤4*b by linarith) hb.le
  have he' : c*b=d:=by unfold c; field_simp [hb.ne']
  change d/a-(b/a)^2≤(b/a)^2/3
  have he'' : 3*a*d≤4*b^2:=by calc
    _=c*(3*a)*b:=by rw [←he']; ring
    _≤_:=by nlinarith
  field_simp [ha.ne'] <;> nlinarith
end PairSampling
