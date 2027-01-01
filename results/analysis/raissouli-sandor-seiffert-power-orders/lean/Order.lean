import Core
import LogMean
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

def O (r t:ℝ) : ℝ := Real.log (B r t)/r

def B_orderD (r t:ℝ) : ℝ := ((1+t)^r*Real.log (1+t)+(1-t)^r*Real.log (1-t))/2

def entropy (r t:ℝ) : ℝ := (((1+t)^r*Real.log ((1+t)^r)+(1-t)^r*Real.log ((1-t)^r))/((1+t)^r+(1-t)^r))-Real.log (B r t)

theorem M_exp {r t:ℝ} (hr:r≠0) (ht:0<t) (hu:t<1) : M r t=Real.exp (O r t) := by
  rw [M,if_neg hr,Real.rpow_def_of_pos (B_pos r (by linarith) hu),O]
  ring_nf

theorem const_rpow_deriv {a:ℝ} (ha:0<a) (r:ℝ) : HasDerivAt (fun r => a^r) (a^r*Real.log a) r := by
  simp_rw [Real.rpow_def_of_pos ha]
  have H := ((hasDerivAt_id r).const_mul (Real.log a)).exp
  simpa [mul_comm] using H

theorem B_order_deriv {t:ℝ} (ht:0<t) (hu:t<1) (r:ℝ) : HasDerivAt (fun r=>B r t) (B_orderD r t) r := by
  exact ((const_rpow_deriv (by linarith : 0<1+t) r).add (const_rpow_deriv (by linarith : 0<1-t) r)).div_const 2

theorem entropy_pos {r t:ℝ} (hr:r≠0) (ht:0<t) (hu:t<1) : 0<entropy r t := by
  have ha : 0<1+t := by positivity
  have hb : 0<1-t := by linarith
  have hne : (1+t)^r≠(1-t)^r := fun he => (show (1+t:ℝ)≠1-t by linarith) ((Real.rpow_left_inj ha.le hb.le hr).mp he)
  exact Stationary.deriv_numerator (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _) hne

theorem order_deriv {r t:ℝ} (hr:r≠0) (ht:0<t) (hu:t<1) : HasDerivAt (fun r=>O r t) (entropy r t/r^2) r := by
  have hp := B_pos r (by linarith) hu
  have H := ((B_order_deriv ht hu r).log hp.ne').div (hasDerivAt_id r) hr
  convert H using 1 <;> try rfl
  simp only [id_eq,mul_one]
  unfold entropy B_orderD B
  rw [Real.log_rpow (by positivity : 0<1+t),Real.log_rpow (by linarith : 0<1-t)]
  field_simp [show (1+t)^r+(1-t)^r≠0 by positivity]

theorem M_order_deriv {r t:ℝ} (hr:r≠0) (ht:0<t) (hu:t<1) :
  HasDerivAt (fun r => M r t) (Real.exp (O r t)*(entropy r t/r^2)) r := by
  have H := (order_deriv hr ht hu).exp
  apply H.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hr] with x hx
  exact M_exp hx ht hu

theorem M_order_deriv_pos {r t:ℝ} (hr:r≠0) (ht:0<t) (hu:t<1) : 0<deriv (fun r => M r t) r := by
  rw [(M_order_deriv hr ht hu).deriv]
  exact mul_pos (Real.exp_pos _) (div_pos (entropy_pos hr ht hu) (sq_pos_of_ne_zero hr))

theorem B_zero_order (t:ℝ) : B 0 t=1 := by simp [B]

def avgLog (t:ℝ) : ℝ := (Real.log (1+t)+Real.log (1-t))/2

theorem avgLog_exp {t:ℝ} (ht:0<t) (hu:t<1) : Real.exp (avgLog t)=√(1-t^2) := by
  have ha : 0<1+t := by positivity
  have hb : 0<1-t := by linarith
  have hv : 0<(1+t)*(1-t) := mul_pos ha hb
  unfold avgLog
  rw [←Real.log_mul ha.ne' hb.ne',div_eq_mul_inv,←Real.rpow_def_of_pos hv,Real.sqrt_eq_rpow]
  congr 1 <;> ring

theorem M_order_cont_zero {t:ℝ} (ht:0<t) (hu:t<1) : ContinuousAt (fun r=>M r t) 0 := by
  have H := ((B_order_deriv ht hu 0).log (by simp [B_zero_order])).tendsto_slope
  rw [slope_fun_def_field] at H
  have H' : Tendsto (fun r=>O r t) (𝓝[≠] (0:ℝ)) (𝓝 (avgLog t)) := by
    simpa [O,B_orderD,B_zero_order,avgLog] using H
  have he := (Real.continuous_exp.continuousAt (x:=avgLog t)).tendsto.comp H'
  have he' : Tendsto (fun r=>M r t) (𝓝[≠] (0:ℝ)) (𝓝 (M 0 t)) := by
    rw [M,if_pos rfl,←avgLog_exp ht hu]
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (M_exp hr ht hu).symm
  exact continuousAt_iff_punctured_nhds.2 he'

theorem M_order_cont {t:ℝ} (ht:0<t) (hu:t<1) : Continuous (fun r => M r t) := by
  apply continuous_iff_continuousAt.2
  intro r; by_cases h:r=0
  · subst r; exact M_order_cont_zero ht hu
  · exact (M_order_deriv h ht hu).continuousAt

theorem M_order_strict {t:ℝ} (ht:0<t) (hu:t<1) : StrictMono (fun r => M r t) := by
  have hc := M_order_cont ht hu
  have hpos : StrictMonoOn (fun r => M r t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn
    intro r hr; rw [interior_Ici] at hr; exact M_order_deriv_pos hr.ne' ht hu
  have hneg : StrictMonoOn (fun r => M r t) (Iic 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic 0) hc.continuousOn
    intro r hr; rw [interior_Iic] at hr; exact M_order_deriv_pos hr.ne ht hu
  intro r s hrs
  by_cases hr:0≤r
  · exact hpos hr (hr.trans hrs.le) hrs
  · by_cases hs:s≤0
    · exact hneg (hrs.le.trans hs) hs hrs
    · exact (hneg (le_of_not_ge hr) (show (0:ℝ)∈Iic 0 by norm_num) (lt_of_not_ge hr)).trans (hpos (show (0:ℝ)∈Ici 0 by norm_num) (le_of_not_ge hs) (lt_of_not_ge hs))

end
end Seiffert
