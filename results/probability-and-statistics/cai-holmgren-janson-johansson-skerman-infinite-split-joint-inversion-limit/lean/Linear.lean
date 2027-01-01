import Setup
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

def tripleLM : E 2 →ₗ[ℝ] E 3 where
  toFun := tripleMap
  map_add' := by
    intro x y; ext i; fin_cases i <;> simp [tripleMap,vec3,PiLp.toLp_apply,PiLp.add_apply] <;> ring
  map_smul' := by
    intro r x; ext i; fin_cases i <;> simp [tripleMap,vec3,PiLp.toLp_apply,PiLp.smul_apply] <;> ring
def tripleCLM : E 2 →L[ℝ] E 3 := tripleLM.toContinuousLinearMap
lemma tripleCLM_apply (x:E 2):tripleCLM x=tripleMap x:=rfl

theorem linear_ok {Ω:Type} [MeasurableSpace Ω] {d e:ℕ} (C:E d→L[ℝ] E e)
    {μ:Measure Ω} {f:Ω→E d} (hf:L2OK μ f):L2OK μ (fun x=>C (f x)):=by
  have hmeas:AEMeasurable (fun x=>C (f x)) μ:=C.continuous.measurable.comp_aemeasurable hf.1
  refine ⟨hmeas,?_⟩
  apply (hf.2.const_mul (‖C‖^2)).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2)

theorem linear_norm {Ω:Type} [MeasurableSpace Ω] {d e:ℕ} (C:E d→L[ℝ] E e)
    {μ:Measure Ω} {f:Ω→E d} (hf:L2OK μ f):L2norm μ (fun x=>C (f x))≤‖C‖*L2norm μ f:=by
  have H (x:Ω):‖C (f x)‖^2≤‖C‖^2*‖f x‖^2:=by rw [←mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2
  have hi:=integral_mono (linear_ok C hf).2 (hf.2.const_mul (‖C‖^2)) H
  rw [integral_const_mul] at hi
  unfold L2norm
  exact (Real.sqrt_le_sqrt hi).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)])

theorem linear_limit (lf:L2Facts) {Ω:Type} [MeasurableSpace Ω] {d e:ℕ} (C:E d→L[ℝ] E e)
    {μ:Measure Ω} {f:ℕ→Ω→E d} {g:Ω→E d} (H:L2Limit μ f g):L2Limit μ (fun n x=>C (f n x)) (fun x=>C (g x)):=by
  refine ⟨linear_ok C H.1,fun n=>linear_ok C (H.2.1 n),?_⟩
  apply squeeze_zero' (Eventually.of_forall (fun _=>Real.sqrt_nonneg _)) (Eventually.of_forall (fun n=>?_)) (by simpa using H.2.2.const_mul ‖C‖)
  simp_rw [←map_sub]
  exact linear_norm C (lf.sub_ok μ _ _ (H.2.1 n) H.1)

theorem linear_output (lf:L2Facts) {d e:ℕ} (C:E d→L[ℝ] E e) (P:Law d):∃ Q:Law e,Q.μ=Measure.map C P.μ:=by
  have H:L2OK P.μ (fun x:E d=>x):=⟨measurable_id.aemeasurable,P.int2⟩
  exact lf.map_law P.μ P.prob _ (linear_ok C H) (by rw [C.integral_comp_comm P.int1,P.center,map_zero])
def linearLaw (lf:L2Facts) {d e:ℕ} (C:E d→L[ℝ] E e) (P:Law d):Law e:=(linear_output lf C P).choose
lemma linearLaw_eq (lf:L2Facts) {d e:ℕ} (C:E d→L[ℝ] E e) (P:Law d):(linearLaw lf C P).μ=Measure.map C P.μ:=(linear_output lf C P).choose_spec
theorem linear_w2 (pf:ProductFacts) (lf:L2Facts) (wf:WassersteinFacts) {d e:ℕ} (C:E d→L[ℝ] E e) (P Q:Law d):
    w2 (linearLaw lf C P) (linearLaw lf C Q)≤‖C‖*w2 P Q:=by
  obtain ⟨joint,hj,hcost⟩:=wf.optimal d P Q
  obtain ⟨hf,hg,hfm,hgm,hfs,hgs,_,_⟩:=coupling_proj_int hj
  have hF:L2OK joint Prod.fst:=⟨measurable_fst.aemeasurable,hfs⟩
  have hG:L2OK joint Prod.snd:=⟨measurable_snd.aemeasurable,hgs⟩
  have hx:Measure.map (fun x:E d×E d=>C x.1) joint=(linearLaw lf C P).μ:=by
    rw [linearLaw_eq,←hj.2.1]; exact pf.map_comp_ae measurable_fst C.continuous.measurable.aemeasurable
  have hy:Measure.map (fun x:E d×E d=>C x.2) joint=(linearLaw lf C Q).μ:=by
    rw [linearLaw_eq,←hj.2.2]; exact pf.map_comp_ae measurable_snd C.continuous.measurable.aemeasurable
  have H:=lf.law_of joint hj.1 _ _ _ _ (linear_ok C hF) (linear_ok C hG) hx hy
  simp_rw [←map_sub] at H
  exact H.trans ((linear_norm C (lf.sub_ok joint _ _ hF hG)).trans_eq (by rw [←hcost]; rfl))

lemma map_finiteSum {d e:ℕ} (C:E d→L[ℝ] E e) (a:RootSpace→ℕ→ℝ) (s:Finset ℕ) (w:RootSpace×(ℕ→E d)):
    C (finiteSum a id s w)=finiteSum a id s (w.1,fun i=>C (w.2 i)):=by unfold finiteSum; rw [map_sum]; simp
theorem linear_affine (lf:L2Facts) (pf:ProductFacts) {d e:ℕ} (C:E d→L[ℝ] E e)
    {μ:Measure RootSpace} {a:RootSpace→ℕ→ℝ} {b:RootSpace→E d} {P:ℕ→Law d} {k:RootSpace→ℕ→ℕ} {Q:Law d}
    (hμ:IsProbabilityMeasure μ) (ha:CoeffOK μ a) (hb:L2OK μ b) (hk:∀ i,Measurable (fun r=>k r i))
    {M:ℝ} (hM:0≤M) (hbound:∀ n,second (linearLaw lf C (P n))≤M)
    (h:AffineRep μ a b P k Q):
    AffineRep μ a (fun r=>C (b r)) (fun n=>linearLaw lf C (P n)) k (linearLaw lf C Q):=by
  obtain ⟨joint,hj,S,hS,hQ⟩:=h
  let F:=fun w:RootSpace×(ℕ→E d)=>(w.1,fun i=>C (w.2 i))
  have hF:Measurable F:=measurable_fst.prodMk (measurable_pi_lambda _ (fun i=>C.continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
  let joint':=Measure.map F joint
  have hj':CondProduct μ (kernelOf (fun n=>linearLaw lf C (P n)) k) joint':=by
    have H:=pf.project μ (kernelOf P k) joint hj C C.continuous.measurable
    have he: (fun r i=>Measure.map C (kernelOf P k r i))=kernelOf (fun n=>linearLaw lf C (P n)) k:=by funext r i; exact (linearLaw_eq lf C _).symm
    rwa [he] at H
  obtain ⟨T,hT,_,_⟩:=series_exists pf lf hj' ha (childOK_id _ _ hk hM hbound)
  have HT:=pf.pullback_limit joint F hF _ _ hT
  have HS:=linear_limit lf C hS
  have HE:(fun n w=>C (finiteSum a id (range n) w))=(fun n=>finiteSum a id (range n)∘F):=by funext n w; exact map_finiteSum C a _ _
  rw [HE] at HS
  have HST:=lf.unique joint _ _ _ HS HT
  have hB':L2OK joint' (fun w=>C (b w.1)):=pf.pullback_ok joint' Prod.fst measurable_fst (fun r=>C (b r)) (by rw [hj'.2.1]; exact linear_ok C hb)
  have hplus:=lf.add_ok joint' T _ hT.1 hB'
  refine ⟨joint',hj',T,hT,?_⟩
  rw [linearLaw_eq,hQ]
  have hB:L2OK joint (fun w=>b w.1):=pf.pullback_ok joint Prod.fst measurable_fst b (by rwa [hj.2.1])
  have hSplus:=lf.add_ok joint S _ hS.1 hB
  have HH:=AEMeasurable.map_map_of_aemeasurable C.continuous.measurable.aemeasurable hSplus.1
  rw [HH,←pf.map_comp_ae hF hplus.1]
  apply Measure.map_congr
  filter_upwards [HST] with w hw
  change C (S w+b w.1)=T (F w)+C (b w.1)
  exact (map_add C ..).trans (congrArg (fun z=>z+C (b w.1)) hw)

end SplitLimit
