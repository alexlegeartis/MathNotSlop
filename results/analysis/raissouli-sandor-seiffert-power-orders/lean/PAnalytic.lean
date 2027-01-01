import PBounds
import PowerCalc
import Arcsin
import InvGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.Module.FiniteDimension
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

def M2 (p : ℝ×ℝ) : ℝ := M p.2 p.1

def Q (p:ℝ×ℝ) : ℝ := M2 p-lowerG p.1

def GraphF (p:ℝ×ℝ) : ℝ×ℝ := (p.1,Q p)

def aPart (t r:ℝ) : ℝ := deriv (M r) t-deriv lowerG t

def bPart (t r:ℝ) : ℝ := Real.exp (O r t)*(entropy r t/r^2)

theorem lowerG_analytic {t:ℝ} (ht:0<t) (hu:t<1) : AnalyticAt ℝ lowerG t := by
  have H := ((analyticAt_const (v:=(2:ℝ))).mul ((analyticAt_id : AnalyticAt ℝ id t).div (arcsin_analytic (by linarith) hu) (Real.arcsin_pos.2 ht).ne')).sub (analyticAt_const (v:=(1:ℝ)))
  apply H.congr
  filter_upwards [lt_mem_nhds ht] with x hx
  simp [lowerG,P_eq hx]

theorem M2_analytic {p:ℝ×ℝ} (ht:0<p.1) (hu:p.1<1) (hr:p.2≠0) : AnalyticAt ℝ M2 p := by
  have hfst : AnalyticAt ℝ (Prod.fst : ℝ×ℝ→ℝ) p := analyticAt_fst
  have hsnd : AnalyticAt ℝ (Prod.snd : ℝ×ℝ→ℝ) p := analyticAt_snd
  have hA : AnalyticAt ℝ (fun z : ℝ×ℝ => 1+z.1) p := analyticAt_const.add hfst
  have hla : AnalyticAt ℝ Real.log ((fun z : ℝ×ℝ => 1+z.1) p) := analyticAt_log (by change 0<1+p.1; linarith)
  have ha : AnalyticAt ℝ (fun z : ℝ×ℝ => Real.log (1+z.1)) p := hla.comp (f:=fun z : ℝ×ℝ => 1+z.1) hA
  have hB : AnalyticAt ℝ (fun z : ℝ×ℝ => 1-z.1) p := analyticAt_const.sub hfst
  have hlb : AnalyticAt ℝ Real.log ((fun z : ℝ×ℝ => 1-z.1) p) := analyticAt_log (by change 0<1-p.1; linarith)
  have hb : AnalyticAt ℝ (fun z : ℝ×ℝ => Real.log (1-z.1)) p := hlb.comp (f:=fun z : ℝ×ℝ => 1-z.1) hB
  have hap : AnalyticAt ℝ (fun z : ℝ×ℝ => Real.exp (z.2*Real.log (1+z.1))) p := analyticAt_rexp.comp (hsnd.mul ha)
  have hbp : AnalyticAt ℝ (fun z : ℝ×ℝ => Real.exp (z.2*Real.log (1-z.1))) p := analyticAt_rexp.comp (hsnd.mul hb)
  have hAB : AnalyticAt ℝ (fun z : ℝ×ℝ => (Real.exp (z.2*Real.log (1+z.1))+Real.exp (z.2*Real.log (1-z.1)))/2) p := (hap.add hbp).div_const
  have he : (Real.exp (p.2*Real.log (1+p.1))+Real.exp (p.2*Real.log (1-p.1)))/2=B p.2 p.1 := by
    rw [B, Real.rpow_def_of_pos (by linarith : 0<1+p.1),Real.rpow_def_of_pos (by linarith : 0<1-p.1)]
    rw [mul_comm p.2 (Real.log (1+p.1)),mul_comm p.2 (Real.log (1-p.1))]
  have hlog : AnalyticAt ℝ (fun z : ℝ×ℝ => Real.log ((Real.exp (z.2*Real.log (1+z.1))+Real.exp (z.2*Real.log (1-z.1)))/2)) p := (analyticAt_log (by positivity)).comp hAB
  have hO : AnalyticAt ℝ (fun z : ℝ×ℝ => Real.log ((Real.exp (z.2*Real.log (1+z.1))+Real.exp (z.2*Real.log (1-z.1)))/2)/z.2) p := hlog.div hsnd hr
  have hM : AnalyticAt ℝ (fun z : ℝ×ℝ => Real.exp (Real.log ((Real.exp (z.2*Real.log (1+z.1))+Real.exp (z.2*Real.log (1-z.1)))/2)/z.2)) p := analyticAt_rexp.comp hO
  apply hM.congr
  have h1 : ∀ᶠ p' in 𝓝 p, 0<p'.1 ∧ p'.1<1 := continuous_fst.continuousAt.eventually (Ioo_mem_nhds ht hu)
  have h2 : ∀ᶠ p' in 𝓝 p, p'.2≠0 := continuous_snd.continuousAt.eventually (eventually_ne_nhds hr)
  filter_upwards [h1,h2] with z hz hz'
  change Real.exp (Real.log ((Real.exp (z.2*Real.log (1+z.1))+Real.exp (z.2*Real.log (1-z.1)))/2)/z.2)=M z.2 z.1
  rw [M_exp hz' hz.1 hz.2,O,B,Real.rpow_def_of_pos (by linarith [hz.1] : 0<1+z.1),Real.rpow_def_of_pos (by linarith [hz.2] : 0<1-z.1)]
  rw [mul_comm z.2 (Real.log (1+z.1)),mul_comm z.2 (Real.log (1-z.1))]

theorem Q_analytic {p:ℝ×ℝ} (ht:0<p.1) (hu:p.1<1) (hr:p.2≠0) : AnalyticAt ℝ Q p :=
  (M2_analytic ht hu hr).sub ((lowerG_analytic ht hu).comp analyticAt_fst)

theorem GraphF_analytic {p:ℝ×ℝ} (ht:0<p.1) (hu:p.1<1) (hr:p.2≠0) : AnalyticAt ℝ GraphF p :=
  analyticAt_fst.prod (Q_analytic ht hu hr)

theorem b_pos {t r:ℝ} (ht:0<t) (hu:t<1) (hr:r≠0) : 0<bPart t r := by
  unfold bPart; exact mul_pos (Real.exp_pos _) (div_pos (entropy_pos hr ht hu) (sq_pos_of_ne_zero hr))

theorem Q_partial_t {t r:ℝ} (ht:0<t) (hu:t<1) (hr:r≠0) : fderiv ℝ Q (t,r) (1,0)=aPart t r := by
  let p : ℝ→ℝ×ℝ := fun x => (x,r)
  have hp : HasDerivAt p (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  have hQ := (Q_analytic (p:=(t,r)) ht hu hr).differentiableAt.hasFDerivAt
  have H := hQ.comp_hasDerivAt t hp
  have hM := M_deriv r hr (by linarith) hu
  have hG := (lowerG_analytic ht hu).differentiableAt.hasDerivAt
  have H' := hM.sub hG
  have H'' : HasDerivAt (fun x => Q (p x)) (aPart t r) t := by
    convert H' using 1 <;> try rfl
    rw [aPart,hM.deriv]
  exact H.unique H''

theorem Q_partial_r {t r:ℝ} (ht:0<t) (hu:t<1) (hr:r≠0) : fderiv ℝ Q (t,r) (0,1)=bPart t r := by
  let p : ℝ→ℝ×ℝ := fun x => (t,x)
  have hp : HasDerivAt p (0,1) r := (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
  have hQ := (Q_analytic (p:=(t,r)) ht hu hr).differentiableAt.hasFDerivAt
  have H := hQ.comp_hasDerivAt r hp
  have H' := (M_order_deriv hr ht hu).sub_const (lowerG t)
  exact H.unique H'

theorem Q_linear {t r:ℝ} (ht:0<t) (hu:t<1) (hr:r≠0) (v:ℝ×ℝ) :
    fderiv ℝ Q (t,r) v = aPart t r*v.1+bPart t r*v.2 := by
  have he : v=v.1 • ((1:ℝ),(0:ℝ))+v.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  nth_rw 1 [he]
  rw [map_add,map_smul,map_smul,Q_partial_t ht hu hr,Q_partial_r ht hu hr]
  simp only [smul_eq_mul]; ring

def triangleEquiv (a b:ℝ) (hb:b≠0) : (ℝ×ℝ) ≃ₗ[ℝ] (ℝ×ℝ) where
  toFun p := (p.1,a*p.1+b*p.2)
  invFun q := (q.1,(q.2-a*q.1)/b)
  left_inv p := by ext <;> simp [hb] <;> field_simp
  right_inv q := by ext <;> simp [hb] <;> field_simp <;> ring
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp [smul_eq_mul] <;> ring

def triangleCLE (a b:ℝ) (hb:b≠0) : (ℝ×ℝ) ≃L[ℝ] (ℝ×ℝ) := (triangleEquiv a b hb).toContinuousLinearEquiv

theorem triangleCLE_apply (a b:ℝ) (hb:b≠0) (p:ℝ×ℝ) : triangleCLE a b hb p=(p.1,a*p.1+b*p.2) := rfl

theorem GraphF_strictDeriv {t r:ℝ} (ht:0<t) (hu:t<1) (hr:r≠0) :
    HasStrictFDerivAt GraphF (triangleCLE (aPart t r) (bPart t r) (b_pos ht hu hr).ne').toContinuousLinearMap (t,r) := by
  have H := (GraphF_analytic (p:=(t,r)) ht hu hr).hasStrictFDerivAt
  have hQ := (Q_analytic (p:=(t,r)) ht hu hr).differentiableAt.hasFDerivAt
  have hF : HasFDerivAt GraphF ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ Q (t,r))) (t,r) := hasFDerivAt_fst.prodMk hQ
  rw [hF.fderiv] at H
  convert H using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  exact Prod.ext rfl (by change aPart t r*v.1+bPart t r*v.2 = fderiv ℝ Q (t,r) v; exact (Q_linear ht hu hr v).symm)

theorem s_analytic {t:ℝ} (ht:t∈Ioo 0 1) : AnalyticAt ℝ sOrder t := by
  let u : ℝ → ℝ×ℝ := fun x => (x,sOrder x)
  have hu : ContinuousAt u t := continuousAt_id.prodMk (s_cont ht)
  have hr : sOrder t≠0 := (s_spec ht).1.1.ne'
  have hf : AnalyticAt ℝ GraphF (u t) := GraphF_analytic ht.1 ht.2 hr
  have hd := GraphF_strictDeriv ht.1 ht.2 hr
  have he : AnalyticAt ℝ (GraphF ∘ u) t := by
    have H : AnalyticAt ℝ (fun x:ℝ => (x,(0:ℝ))) t := analyticAt_id.prod analyticAt_const
    apply H.congr
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    unfold GraphF Q M2 u
    simp [(s_spec hx).2]
  have H := Stationary.graph_analytic (triangleCLE (aPart t (sOrder t)) (bPart t (sOrder t)) (b_pos ht.1 ht.2 hr).ne') hu hf hd he
  exact analyticAt_snd.comp H

theorem stationary_iff {t:ℝ} (ht:t∈Ioo 0 1) : deriv (M (sOrder t)) t=deriv lowerG t ↔ deriv sOrder t=0 := by
  let u : ℝ→ℝ×ℝ := fun x => (x,sOrder x)
  have hS := (s_analytic ht).differentiableAt.hasDerivAt
  have hU : HasDerivAt u (1,deriv sOrder t) t := (hasDerivAt_id t).prodMk hS
  have hr : sOrder t≠0 := (s_spec ht).1.1.ne'
  have hb := b_pos ht.1 ht.2 hr
  have H := (GraphF_strictDeriv ht.1 ht.2 hr).hasFDerivAt.comp_hasDerivAt t hU
  have H' : HasDerivAt (GraphF ∘ u) ((1:ℝ),(0:ℝ)) t := by
    apply ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    unfold GraphF Q M2 u
    simp [(s_spec hx).2]
  have hEq := H.unique H'
  have hsecond := congrArg Prod.snd hEq
  change aPart t (sOrder t)*1+bPart t (sOrder t)*deriv sOrder t=0 at hsecond
  unfold aPart at hsecond
  constructor
  · intro h; rw [h,sub_self,zero_mul,zero_add] at hsecond
    exact (mul_eq_zero.mp hsecond).resolve_left hb.ne'
  · intro h; rw [h,mul_zero,add_zero,mul_one] at hsecond
    exact sub_eq_zero.mp hsecond

end
end Seiffert
