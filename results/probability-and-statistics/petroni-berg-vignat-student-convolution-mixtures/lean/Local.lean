import Taylor
import Kernel
noncomputable section
open Real Set Filter Topology Finset
namespace StudentMix

def singular (r:ℝ) (logTerm:Bool) (u:ℝ):ℝ := u^r*(if logTerm then Real.log u else 1)

def GermForm (r:ℝ) (logTerm:Bool) (f:ℝ→ℝ):Prop :=
  ∃ A B:ℝ→ℝ,AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), f u=A (u^2)+singular r logTerm u*B (u^2)

def GeneratingGerm (r:ℝ) (logTerm:Bool) (f:ℝ→ℝ):Prop :=
  ∃ A B:ℝ→ℝ,AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧ A 0=1 ∧ B 0≠0 ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), f u=A (u^2)+singular r logTerm u*B (u^2)

-- Exact local series form obtained from DLMF 10.25.2 and 10.27.4,
-- or the integer logarithmic series 10.31.1. In both cases the stated
-- nonzero leading singular coefficient is part of the classical series.
structure SmallPrior : Prop where
  noninteger:∀ ν:ℝ,0<ν→(∀ n:ℕ,ν≠n)→GeneratingGerm (2*ν) false (k ν)
  integer:∀ m:ℕ,0<m→GeneratingGerm (2*(m:ℝ)) true (k m)

lemma GeneratingGerm.toGerm {r:ℝ} {b:Bool} {f:ℝ→ℝ} (h:GeneratingGerm r b f):GermForm r b f:=by
  obtain ⟨A,B,hA,hB,_,_,h⟩:=h
  exact ⟨A,B,hA,hB,h⟩

lemma positive_scale_tendsto {c:ℝ} (hc:0<c):
    Tendsto (fun u:ℝ=>c*u) (𝓝[>] 0) (𝓝[>] 0):=by
  rw [nhdsWithin]
  apply tendsto_inf.2
  refine ⟨?_,?_⟩
  · have H:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    change Tendsto (fun u:ℝ=>c*u) (𝓝[>] 0) (𝓝 0)
    simpa using H.const_mul c
  · apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_pos hc hu

lemma analytic_scaled {f:ℝ→ℝ} (hf:AnalyticAt ℝ f 0) (c:ℝ):
    AnalyticAt ℝ (fun x=>f (c^2*x)) 0:=by
  have H:AnalyticAt ℝ (fun x:ℝ=>c^2*x) 0:=analyticAt_const.mul analyticAt_id
  have HH:AnalyticAt ℝ f ((fun x:ℝ=>c^2*x) 0):=by simpa using hf
  exact HH.comp H

lemma rpow_even_nat {u:ℝ} (hu:0<u) (j:ℕ):u^(2*(j:ℝ))=(u^2)^j:=by
  rw [Real.rpow_mul hu.le,Real.rpow_two,Real.rpow_natCast]

lemma scale_nonlog {r c:ℝ} (hc:0<c) (j:ℕ) {f:ℝ→ℝ}
    (h:GermForm (r+2*(j:ℝ)) false f):GermForm r false (fun u=>f (c*u)):=by
  obtain ⟨A,B,hA,hB,h⟩:=h
  refine ⟨fun x=>A (c^2*x),fun x=>c^(r+2*(j:ℝ))*x^j*B (c^2*x),analytic_scaled hA c,?_ ,?_⟩
  · exact (analyticAt_const.mul (analyticAt_id.pow j)).mul (analytic_scaled hB c)
  · filter_upwards [(positive_scale_tendsto hc).eventually h,self_mem_nhdsWithin] with u hu' hu
    change 0<u at hu
    rw [hu']
    simp only [singular,Bool.false_eq_true,if_false,mul_one]
    rw [Real.mul_rpow hc.le hu.le,Real.rpow_add hu,rpow_even_nat hu]
    rw [mul_pow]
    ring

lemma scale_log (m j:ℕ) {c:ℝ} (hc:0<c) {f:ℝ→ℝ}
    (h:GermForm (2*(m:ℝ)+2*(j:ℝ)) true f):
    GermForm (2*(m:ℝ)) true (fun u=>f (c*u)):=by
  obtain ⟨A,B,hA,hB,h⟩:=h
  let C:=c^(2*(m:ℝ)+2*(j:ℝ))
  refine ⟨fun x=>A (c^2*x)+C*x^(m+j)*Real.log c*B (c^2*x),
    fun x=>C*x^j*B (c^2*x),?_ ,?_ ,?_⟩
  · exact (analytic_scaled hA c).add (((analyticAt_const.mul (analyticAt_id.pow (m+j))).mul analyticAt_const).mul (analytic_scaled hB c))
  · exact (analyticAt_const.mul (analyticAt_id.pow j)).mul (analytic_scaled hB c)
  · filter_upwards [(positive_scale_tendsto hc).eventually h,self_mem_nhdsWithin] with u hu' hu
    change 0<u at hu
    rw [hu']
    simp only [singular,if_true]
    rw [Real.mul_rpow hc.le hu.le,Real.rpow_add hu,rpow_even_nat hu m,rpow_even_nat hu j,
        Real.log_mul hc.ne' hu.ne',mul_pow,pow_add]
    unfold C
    ring

lemma germ_zero (r:ℝ) (b:Bool):GermForm r b (fun _=>0):=
  ⟨fun _=>0,fun _=>0,analyticAt_const,analyticAt_const,Eventually.of_forall (fun _=>by simp)⟩

lemma germ_mul {r w:ℝ} {b:Bool} {f:ℝ→ℝ} (h:GermForm r b f):
    GermForm r b (fun u=>w*f u):=by
  obtain ⟨A,B,hA,hB,h⟩:=h
  refine ⟨fun s=>w*A s,fun s=>w*B s,analyticAt_const.mul hA,analyticAt_const.mul hB,?_⟩
  filter_upwards [h] with u hu
  rw [hu]; ring

lemma germ_add {r:ℝ} {b:Bool} {f g:ℝ→ℝ} (hf:GermForm r b f) (hg:GermForm r b g):
    GermForm r b (fun u=>f u+g u):=by
  obtain ⟨A,B,hA,hB,h⟩:=hf
  obtain ⟨C,D,hC,hD,h'⟩:=hg
  refine ⟨fun s=>A s+C s,fun s=>B s+D s,hA.add hC,hB.add hD,?_⟩
  filter_upwards [h,h'] with u hu hv
  rw [hu,hv]; ring

lemma germ_sum {r:ℝ} {b:Bool} (S:Finset ℕ) (f:ℕ→ℝ→ℝ)
    (h:∀ j∈S,GermForm r b (f j)):GermForm r b (fun u=>∑ j∈S,f j u):=by
  induction S using Finset.induction_on with
  | empty => simpa using germ_zero r b
  | insert j S hj ih =>
    have H:=germ_add (h j (mem_insert_self _ _)) (ih (fun k hk=>h k (mem_insert_of_mem hk)))
    simpa [sum_insert hj] using H

lemma germ_congr {r:ℝ} {b:Bool} {f g:ℝ→ℝ} (h:GermForm r b f)
    (he:∀ᶠ u in 𝓝[>] (0:ℝ),f u=g u):GermForm r b g:=by
  obtain ⟨A,B,hA,hB,h⟩:=h
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [h,he] with u h₁ h₂
  rw [←h₂,h₁]

lemma sing_tendsto {r:ℝ} (hr:0<r) (b:Bool):
    Tendsto (singular r b) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  cases b
  · have H:Tendsto (fun u:ℝ=>u^r) (𝓝[>] 0) (𝓝 0):=by
      simpa [Real.zero_rpow hr.ne'] using ((Real.continuous_rpow_const hr.le).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    exact H.congr' (Eventually.of_forall (fun u=>by simp [singular]))
  · have H:Tendsto (fun u:ℝ=>u^r*log u) (𝓝[>] 0) (𝓝 0):=by
      simpa only [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero hr
    exact H.congr' (Eventually.of_forall (fun u=>by simp [singular]))

lemma sing_ne {r:ℝ} (b:Bool) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),singular r b u≠0:=by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu hu1
  change 0<u at hu
  unfold singular
  cases b
  · simp [Real.rpow_pos_of_pos hu r |>.ne']
  · rw [if_pos rfl]; exact mul_ne_zero (Real.rpow_pos_of_pos hu r).ne' (Real.log_neg hu hu1).ne

-- A generating germ and its real power lying in the same analytic
-- two-term family force a finite limit of the quadratic residual.
lemma power_residual {r c:ℝ} (hr:0<r) (b:Bool) {f:ℝ→ℝ}
    (h:GeneratingGerm r b f) (hg:GermForm r b (fun u=>f u^c)):
    ∃ E F:ℝ→ℝ,AnalyticAt ℝ E 0∧AnalyticAt ℝ F 0∧
      ∃ B0:ℝ,B0≠0 ∧ Tendsto
        (fun u=> (E (u^2)+singular r b u*F (u^2))/(singular r b u)^2)
        (𝓝[>] (0:ℝ)) (𝓝 (B0^2*(c*(c-1)/2))):=by
  obtain ⟨A,B,hA,hB,A0,B0,hf⟩:=h
  obtain ⟨C,D,hC,hD,hfc⟩:=hg
  obtain ⟨ψ,hψ,hψ0,hTaylor⟩:=taylor_analytic c
  let Aexp:ℝ→ℝ:=fun x=>Real.exp (Real.log (A x)*c)
  let Aexp':ℝ→ℝ:=fun x=>Real.exp (Real.log (A x)*(c-1))
  have hAl:AnalyticAt ℝ (fun x=>Real.log (A x)) 0:=hA.log (by rw [A0]; norm_num)
  have heA:AnalyticAt ℝ Aexp 0:=analyticAt_rexp.comp (hAl.mul analyticAt_const)
  have heA':AnalyticAt ℝ Aexp' 0:=analyticAt_rexp.comp (hAl.mul analyticAt_const)
  let E:=fun x=>C x-Aexp x
  let F:=fun x=>D x-c*Aexp' x*B x
  refine ⟨E,F,hC.sub heA,hD.sub ((analyticAt_const.mul heA').mul hB),B 0,B0,?_⟩
  have hsq:Tendsto (fun u:ℝ=>u^2) (𝓝[>] 0) (𝓝 0):=by
    simpa using (show Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  have hAt:Tendsto (fun u:ℝ=>A (u^2)) (𝓝[>] 0) (𝓝 1):=by
    rw [←A0]; exact hA.continuousAt.tendsto.comp hsq
  have hBt:Tendsto (fun u:ℝ=>B (u^2)) (𝓝[>] 0) (𝓝 (B 0)):=hB.continuousAt.tendsto.comp hsq
  let Y:ℝ→ℝ:=fun u=>singular r b u*(B (u^2)/A (u^2))
  have hY:Tendsto Y (𝓝[>] 0) (𝓝 0):=by
    simpa [Y] using (sing_tendsto hr b).mul (hBt.div hAt one_ne_zero)
  have hApos:∀ᶠ u in 𝓝[>] (0:ℝ),0<A (u^2):=hAt.eventually (Ioi_mem_nhds zero_lt_one)
  have hYpos:∀ᶠ u in 𝓝[>] (0:ℝ),0<1+Y u:=by
    filter_upwards [hY.eventually (Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num))] with u hu
    change -1<Y u at hu
    linarith
  have hP:Tendsto (fun u:ℝ=>Aexp (u^2)) (𝓝[>] 0) (𝓝 1):=by
    have H:=heA.continuousAt.tendsto.comp hsq
    simpa [Aexp,A0,Function.comp_def] using H
  have hratio:=((hP.mul ((hBt.div hAt one_ne_zero).pow 2)).mul (hψ.continuousAt.tendsto.comp hY))
  rw [hψ0] at hratio
  simp only [div_one,one_mul] at hratio
  apply hratio.congr'
  filter_upwards [hf,hfc,hApos,hYpos,hY.eventually hTaylor,sing_ne (r:=r) b] with u hfu hcu ha hy hT hs
  have hk:f u=A (u^2)*(1+Y u):=by
    rw [hfu]
    unfold Y
    field_simp [ha.ne']
  have HH:(f u)^c=A (u^2)^c*(1+c*Y u+(Y u)^2*ψ (Y u)):=by
    rw [hk,Real.mul_rpow ha.le hy.le,hT]
  have HE:Aexp (u^2)=A (u^2)^c:=(Real.rpow_def_of_pos ha c).symm
  have HF:Aexp' (u^2)=A (u^2)^(c-1):=(Real.rpow_def_of_pos ha (c-1)).symm
  have Hdiv:A (u^2)^(c-1)=A (u^2)^c/A (u^2):=by rw [Real.rpow_sub ha,Real.rpow_one]
  unfold E F
  rw [HE,HF,Hdiv]
  have Hsum:C (u^2)+singular r b u*D (u^2)=
      A (u^2)^c*(1+c*Y u+(Y u)^2*ψ (Y u)):=hcu.symm.trans HH
  have Hrem:(C (u^2)-A (u^2)^c)+singular r b u*(D (u^2)-c*(A (u^2)^c/A (u^2))*B (u^2))=
    A (u^2)^c*(Y u)^2*ψ (Y u):=by
    unfold Y at Hsum ⊢
    field_simp [ha.ne'] at Hsum ⊢
    linear_combination Hsum
  rw [Hrem]
  change A (u^2)^c*(B (u^2)/A (u^2))^2*ψ (Y u) =
    A (u^2)^c*(Y u)^2*ψ (Y u)/(singular r b u)^2
  have Hsq:(Y u)^2=(singular r b u)^2*(B (u^2)/A (u^2))^2:=by unfold Y; ring
  rw [Hsq]
  field_simp [hs]

theorem no_nonhalf_germ {ν c:ℝ} (hν:0<ν) (hc:0<c) (hn:∀ n:ℕ,2*ν≠n)
    {f:ℝ→ℝ} (h:GeneratingGerm (2*ν) false f)
    (hg:GermForm (2*ν) false (fun u=>f u^c)):c=1:=by
  obtain ⟨E,F,hE,hF,B0,hB,H⟩:=power_residual (by linarith : 0<2*ν) false h hg
  have hh:Tendsto (fun u:ℝ=>(E (u^2)+u^(2*ν)*F (u^2))/u^(4*ν)) (𝓝[>] 0)
      (𝓝 (B0^2*(c*(c-1)/2))):=by
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0<u at hu
    simp only [singular,Bool.false_eq_true,if_false,mul_one]
    have Hpow:u^(4*ν)=(u^(2*ν))^2:=by rw [show 4*ν=(2*ν)*2 by ring,Real.rpow_mul hu.le,Real.rpow_two]
    rw [Hpow]
  have hz:=Germs.analytic_gap hE hF hν hn hh
  have hb:0<B0^2:=sq_pos_of_ne_zero hB
  rcases mul_eq_zero.mp hz with h'|h'
  · linarith
  · rcases mul_eq_zero.mp (show c*(c-1)=0 by linarith) with h0|h1 <;> linarith

theorem no_integer_germ {m:ℕ} {c:ℝ} (hm:0<m) (hc:0<c)
    {f:ℝ→ℝ} (h:GeneratingGerm (2*(m:ℝ)) true f)
    (hg:GermForm (2*(m:ℝ)) true (fun u=>f u^c)):c=1:=by
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  obtain ⟨E,F,hE,hF,B0,hB,H⟩:=power_residual (by linarith : 0<2*(m:ℝ)) true h hg
  obtain ⟨j,g,hg',hj,ej⟩:=Germs.lead E hE (4*(m:ℝ))
  obtain ⟨l,k',hk,hl,el⟩:=Germs.lead F hF (2*(m:ℝ))
  have hh:Tendsto (fun u:ℝ=>(u^(2*(j:ℝ))*g u+u^(2*(m:ℝ)+2*(l:ℝ))*k' u*Real.log u)/
      (u^(4*(m:ℝ))*Real.log u^2)) (𝓝[>] 0) (𝓝 (B0^2*(c*(c-1)/2))):=by
    apply H.congr'
    filter_upwards [ej,el,self_mem_nhdsWithin] with u hu hv hp
    change 0<u at hp
    simp only [singular,if_true]
    have Hpow:u^(4*(m:ℝ))=(u^(2*(m:ℝ)))^2:=by rw [show 4*(m:ℝ)=(2*(m:ℝ))*2 by ring,Real.rpow_mul hp.le,Real.rpow_two]
    rw [hu,hv,Real.rpow_add hp,mul_pow,Hpow]
    ring
  have hk' : k' 0≠0∨4*(m:ℝ)<2*(m:ℝ)+2*(l:ℝ):=hl.imp id (fun h=>by linarith)
  have hz:=Germs.log_compare hg' hk hj hk' hh
  have hb:0<B0^2:=sq_pos_of_ne_zero hB
  rcases mul_eq_zero.mp hz with h'|h'
  · linarith
  · rcases mul_eq_zero.mp (show c*(c-1)=0 by linarith) with h0|h1 <;> linarith

end StudentMix
