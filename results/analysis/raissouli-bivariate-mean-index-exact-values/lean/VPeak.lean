import Hyperbolic
import Crossing
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

def fV (t:ℝ) : ℝ := Real.log (2*C t/(C t+1))/2
def fpV (t:ℝ) : ℝ := S t/(2*C t*(C t+1))
def fppV (t:ℝ) : ℝ := (1+C t-(C t)^2)/(2*(C t)^2*(C t+1))
def hV (t:ℝ) : ℝ := fV t-t*fpV t

theorem fV_deriv (t:ℝ) : HasDerivAt fV (fpV t) t := by
  have hc := Cpos t
  have hp : 0<C t+1 := by positivity
  have hq : 0<2*C t/(C t+1) := by positivity
  have H := ((((cosh_deriv t).const_mul 2).div ((cosh_deriv t).add_const 1) hp.ne').log hq.ne').div_const 2
  convert H using 1 <;> try rfl
  change S t/(2*C t*(C t+1)) = (2*S t*(C t+1)-2*C t*S t)/(C t+1)^2/(2*C t/(C t+1))/2
  field_simp [hc.ne',hp.ne']
  <;> ring

theorem fpV_deriv (t:ℝ) : HasDerivAt fpV (fppV t) t := by
  have hc := Cpos t
  have hp : 0<C t+1 := by positivity
  have hd : 0<2*C t*(C t+1) := by positivity
  have H := (sinh_deriv t).div (((cosh_deriv t).const_mul 2).mul ((cosh_deriv t).add_const 1)) hd.ne'
  convert H using 1 <;> try rfl
  change (1+C t-(C t)^2)/(2*(C t)^2*(C t+1)) =
    (C t*(2*C t*(C t+1))-S t*(2*S t*(C t+1)+2*C t*S t))/(2*C t*(C t+1))^2
  have he : (S t)^2=(C t)^2-1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  have hnum : C t*(2*C t*(C t+1))-S t*(2*S t*(C t+1)+2*C t*S t)=
      2*(C t+1)*(1+C t-(C t)^2) := by
    calc
      _=2*(C t)^2*(C t+1)-2*(S t)^2*(2*C t+1) := by ring
      _=_ := by rw [he]; ring
  rw [hnum]
  field_simp [hc.ne',hp.ne']
  <;> ring

theorem hV_deriv (t:ℝ) : HasDerivAt hV (-t*fppV t) t := by
  have H := (fV_deriv t).sub ((hasDerivAt_id t).mul (fpV_deriv t))
  convert H using 1 <;> try rfl
  simp

theorem fV_pos {t:ℝ} (ht:0<t) : 0<fV t := by
  unfold fV
  apply div_pos _ (by norm_num)
  apply Real.log_pos
  exact (lt_div_iff₀ (by linarith [Cpos t] : 0<C t+1)).mpr (by linarith [CgtOne ht])

theorem fV_mono : StrictMonoOn fV (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_iff_continuousAt.mpr (fun x=>(fV_deriv x).continuousAt)).continuousOn
  intro t ht
  rw [interior_Ici] at ht
  rw [(fV_deriv t).deriv]
  unfold fpV
  exact div_pos (Spos ht) (by positivity [Cpos t])

theorem V_curve_change : ∃ c:ℝ,0<c ∧
    (∀ t,0<t→t<c→0<fppV t) ∧ (∀ t,c<t→fppV t<0) := by
  let p := fun t:ℝ=>(C t)^2-C t-1
  have hc : Continuous p := ((cosh_cont.pow 2).sub cosh_cont).sub continuous_const
  have hm : StrictMonoOn p (Ici 0) := by
    intro x hx y hy hxy
    have H := cosh_strict hx hy hxy
    have H' := mul_pos (sub_pos.mpr H) (show 0<C y+C x-1 by linarith [Cone x,Cone y])
    dsimp [p]
    nlinarith
  have h0 : p 0<0 := by norm_num [p]
  have h2 : 0<p 2 := by
    have H := Cquadratic (show (0:ℝ)≤2 by norm_num)
    norm_num at H
    dsimp [p]
    nlinarith [sq_nonneg (C 2-3)]
  obtain ⟨c,hc⟩ := increasing_cross hc.continuousOn hm h0 ⟨2,by norm_num,h2⟩
  refine ⟨c,hc.1,?_ ,?_⟩
  · intro t ht htc
    unfold fppV
    exact div_pos (by have H := hc.2.2.1 t ht htc; dsimp [p] at H; linarith) (by positivity [Cpos t])
  · intro t hct
    unfold fppV
    exact div_neg_of_neg_of_pos (by have H := hc.2.2.2 t hct; dsimp [p] at H; linarith) (by positivity [Cpos t])

theorem hV_eventual_pos : ∃ t:ℝ,0≤t∧0<hV t := by
  let t := 2+1/fV 1
  have hp := fV_pos (show (0:ℝ)<1 by norm_num)
  have ht : 1<t := by unfold t; have H := div_pos (by norm_num : (0:ℝ)<1) hp; linarith
  have htp : 0<t := by linarith
  have hf : fV 1<fV t := fV_mono (by norm_num) (by exact htp.le) ht
  have hbound : t*fpV t≤1/t := by
    unfold fpV
    rw [← mul_div_assoc]
    have hc := Cpos t
    have hC := Cquadratic htp.le
    have hS := SltC t
    calc
      t*S t/(2*C t*(C t+1)) ≤ t*C t/(2*C t*(C t+1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS.le htp.le) (by positivity)
      _=t/(2*(C t+1)) := by field_simp [hc.ne'] <;> ring
      _≤1/t := by
        apply (div_le_div_iff₀ (by positivity [Cpos t]) htp).mpr
        linarith
  have hinv : 1/t<fV 1 := by
    apply (div_lt_iff₀ htp).mpr
    dsimp [t]
    have he : fV 1*(1/fV 1)=1 := by field_simp [hp.ne']
    rw [mul_add,he]
    linarith
  exact ⟨t,htp.le,by unfold hV; linarith⟩

theorem hV_cross : ∃ c,Crossing hV c := by
  obtain ⟨c,hc,hi,ha⟩ := V_curve_change
  have hcont : Continuous hV := continuous_iff_continuousAt.mpr fun x=>(hV_deriv x).continuousAt
  have h0 : hV 0=0 := by norm_num [hV,fV,fpV]
  obtain ⟨r,hr,_⟩ := crossing_from_deriv hc hcont.continuousOn h0
    (fun t ht h=>by rw [(hV_deriv t).deriv]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (hi t ht h))
    (fun t h=>by rw [(hV_deriv t).deriv]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hc.trans h)) (ha t h))
    hV_eventual_pos
  exact ⟨r,hr⟩

theorem V_peak : ∃ τ:ℝ,Crossing hV τ ∧
    (∀ t,0<t→fV t/t≤fV τ/τ) ∧
    (∀ t,0<t→fV t/t=fV τ/τ→t=τ) ∧ fV τ/τ=fpV τ := by
  obtain ⟨τ,hτ⟩ := hV_cross
  exact ⟨τ,hτ,ratio_maximum hτ (fun t _=>fV_deriv t) (fun _ _=>rfl)⟩
end Raissouli
