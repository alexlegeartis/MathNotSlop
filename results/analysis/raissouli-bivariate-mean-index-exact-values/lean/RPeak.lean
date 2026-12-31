import RSign
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

-- Continuous extensions remove all Taylor-expansion obligations at zero.
def fR (t:ℝ) : ℝ := Real.log (C t/Sratio t)
def fpR (t:ℝ) : ℝ := 1/t-2/S (2*t)
def fppR (t:ℝ) : ℝ := -1/t^2+4*C (2*t)/(S (2*t))^2
def hR (t:ℝ) : ℝ := fR t-1+(Sratio (2*t))⁻¹

theorem fR_eq {t:ℝ} (ht:0<t) : fR t=Real.log (t/T t) := by
  unfold fR
  rw [Sratio_eq ht.ne',Real.tanh_eq_sinh_div_cosh]
  congr 1
  field_simp [(Cpos t).ne',(Spos ht).ne',ht.ne']
  <;> ring

theorem fR_pos {t:ℝ} (ht:0<t) : 0<fR t := by
  rw [fR_eq ht]
  apply Real.log_pos
  exact (lt_div_iff₀ (Tpos ht)).mpr (by simpa using Tlt ht)

theorem fR_deriv {t:ℝ} (ht:0<t) : HasDerivAt fR (fpR t) t := by
  have hc := Cpos t
  have hs := Sratio_pos ht.le
  have H := ((cosh_deriv t).div (Sratio_deriv ht.ne') hs.ne').log (div_pos hc hs).ne'
  convert H using 1 <;> try rfl
  change 1/t-2/S (2*t) =
    (S t*Sratio t-C t*((C t*t-S t)/t^2))/(Sratio t)^2/(C t/Sratio t)
  rw [Sratio_eq ht.ne',Real.sinh_two_mul]
  have hC : (C t)^2-(S t)^2=1 := Real.cosh_sq_sub_sinh_sq t
  field_simp [hc.ne',(Spos ht).ne',ht.ne']
  <;> nlinarith [hC]

theorem fpR_deriv {t:ℝ} (ht:0<t) : HasDerivAt fpR (fppR t) t := by
  have hp : 0<2*t := by linarith
  have H := ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht.ne').sub
    ((hasDerivAt_const t (2:ℝ)).div ((sinh_deriv (2*t)).comp t ((hasDerivAt_id t).const_mul 2)) (Spos hp).ne')
  convert H using 1 <;> try rfl
  unfold fppR
  simp [_root_.id_def]
  ring

theorem hR_eq {t:ℝ} (ht:0<t) : hR t=fR t-t*fpR t := by
  have hp : 0<2*t := by linarith
  unfold hR fpR
  rw [Sratio_eq hp.ne']
  field_simp [ht.ne',hp.ne',(Spos hp).ne']
  <;> ring

theorem hR_cont : ContinuousOn hR (Ici 0) := by
  have hf : ContinuousOn fR (Ici 0) :=
    ((cosh_cont.continuousOn.div Sratio_cont.continuousOn (fun t ht=>(Sratio_pos ht).ne')).log
      (fun t ht=>(div_pos (Cpos t) (Sratio_pos ht)).ne'))
  unfold hR
  apply (hf.sub continuousOn_const).add
  apply (Sratio_cont.comp (continuous_const.mul continuous_id)).continuousOn.inv₀
  intro t ht
  exact (Sratio_pos (by have H : 0≤t := ht; linarith : 0≤2*t)).ne'

theorem hR_deriv {t:ℝ} (ht:0<t) : HasDerivAt hR (-t*fppR t) t := by
  have H := (fR_deriv ht).sub ((hasDerivAt_id t).mul (fpR_deriv ht))
  have H' : HasDerivAt (fun x:ℝ=>fR x-x*fpR x) (-t*fppR t) t := by
    convert H using 1 <;> try rfl
    simp
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact hR_eq hx

theorem R_curve_change : ∃ c:ℝ,0<c ∧
    (∀ t,0<t→t<c→0<fppR t) ∧ (∀ t,c<t→fppR t<0) := by
  obtain ⟨r,hr⟩ := s_cross
  have he (t:ℝ) (ht:0<t) : fppR t= -sFun (2*t)/(t^2*(S (2*t))^2) := by
    unfold fppR sFun
    generalize hS : S (2*t)=a
    generalize hC : C (2*t)=b
    have ha : a≠0 := by rw [← hS]; exact (Spos (show 0<2*t by linarith)).ne'
    field_simp [ht.ne',ha]
    <;> ring
  refine ⟨r/2,by linarith [hr.1],?_ ,?_⟩
  · intro t ht htr
    rw [he t ht]
    exact div_pos (neg_pos.mpr (hr.2.2.1 (2*t) (by linarith) (by linarith))) (by positivity [Spos (show 0<2*t by linarith)])
  · intro t hrt
    have ht : 0<t := by linarith [hr.1]
    rw [he t ht]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hr.2.2.2 (2*t) (by linarith))) (by positivity [Spos (show 0<2*t by linarith)])

theorem hR_eventual_pos : ∃ t:ℝ,0≤t∧0<hR t := by
  let t := Real.exp 2
  have ht : 0<t := Real.exp_pos _
  have hx : t<t/T t := by
    apply (lt_div_iff₀ (Tpos ht)).mpr
    calc
      t*T t<t*1 := mul_lt_mul_of_pos_left (TltOne t) ht
      _=t := by ring
  have hf : 2<fR t := by
    rw [fR_eq ht]
    have H := Real.log_lt_log ht hx
    dsimp [t] at H
    simpa using H
  exact ⟨t,ht.le,by unfold hR; have H := inv_pos.mpr (Sratio_pos (show 0≤2*t by linarith)); linarith⟩

theorem hR_cross : ∃ c,Crossing hR c := by
  obtain ⟨c,hc,hi,ha⟩ := R_curve_change
  have h0 : hR 0=0 := by norm_num [hR,fR,Sratio_zero]
  obtain ⟨r,hr,_⟩ := crossing_from_deriv hc hR_cont h0
    (fun t ht h=>by rw [(hR_deriv ht).deriv]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (hi t ht h))
    (fun t h=>by rw [(hR_deriv (hc.trans h)).deriv]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hc.trans h)) (ha t h))
    hR_eventual_pos
  exact ⟨r,hr⟩

theorem R_peak : ∃ τ:ℝ,Crossing hR τ ∧
    (∀ t,0<t→fR t/t≤fR τ/τ) ∧
    (∀ t,0<t→fR t/t=fR τ/τ→t=τ) ∧ fR τ/τ=fpR τ := by
  obtain ⟨τ,hτ⟩ := hR_cross
  exact ⟨τ,hτ,ratio_maximum hτ (fun _ ht=>fR_deriv ht) (fun _ ht=>hR_eq ht)⟩
end Raissouli
