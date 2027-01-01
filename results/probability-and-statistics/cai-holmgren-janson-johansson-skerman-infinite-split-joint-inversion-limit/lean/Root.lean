import Law
import EmpLimit
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal
namespace SplitLimit
abbrev RootSpace := (ℕ→ℝ) × ((ℕ→ℕ) × ℝ)
def V (r:RootSpace):ℕ→ℝ:=r.1
def J (r:RootSpace):ℕ→ℕ:=r.2.1
def U (r:RootSpace):ℝ:=r.2.2
lemma measurable_V (i:ℕ):Measurable (fun r:RootSpace=>V r i):=(measurable_pi_apply i).comp measurable_fst
lemma measurable_J (i:ℕ):Measurable (fun r:RootSpace=>J r i):=(measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
lemma measurable_U:Measurable U:=measurable_snd.comp measurable_snd

def gamma (a:ℝ):ℝ:=1-a
def admissible (a:ℝ):Prop:=a<1 ∧ (0≤a ∨ ∃ m:ℕ,2≤m ∧ a=-(1:ℝ)/((m:ℝ)-1))
lemma gamma_pos {a:ℝ} (ha:admissible a):0<gamma a:=sub_pos.mpr ha.1

def betaShape (α β:ℝ) (x:ℝ):ℝ:=if 0<x ∧ x<1 then x^(α-1)*(1-x)^(β-1) else 0
def betaLaw (α β:ℝ):Measure ℝ:=if β≤0 then Measure.dirac 1 else
  volume.withDensity (fun x=>ENNReal.ofReal (betaShape α β x/(∫ y:ℝ,betaShape α β y ∂volume)))
def stick (b:ℕ→ℝ) (i:ℕ):ℝ:=b i*∏ j∈range i,(1-b j)
def GemMarginal (a:ℝ) (μ:Measure RootSpace):Prop:=∃ ν:Measure (ℕ→ℝ),IsProbabilityMeasure ν ∧
  (∀ s:Finset ℕ,∀ D:ℕ→Set ℝ,(∀ i,MeasurableSet (D i))→ν {b|∀ i∈s,b i∈D i}=
     ∏ i∈s,betaLaw (gamma a) (1+(i:ℝ)*a) (D i)) ∧ Measure.map stick ν=Measure.map V μ

-- All finite conditional samples and independent uniform rank, expressed
-- in terms of actual measures and cylinders (not a new limit statement).
def ConditionalRoot (μ:Measure RootSpace):Prop:=∀ (D:Set (ℕ→ℝ)) (B:Set ℝ) (s:Finset ℕ) (f:ℕ→ℕ),
  MeasurableSet D→MeasurableSet B→
  μ {r|V r∈D ∧ U r∈B ∧ ∀ j∈s,J r j=f j} =
  volume (B∩Icc (0:ℝ) 1) * (∫⁻ r in V ⁻¹' D,∏ j∈s,ENNReal.ofReal (V r (f j)) ∂μ)

-- Janson 2017 arXiv v1 Th1.5, Lem4.1 and Ex4.2 + ordinary
-- conditional IID SLLN and the explicit Beta(gamma,1) integrals.
-- These are established population/sample facts. Importantly no empirical
-- entropy bound or convergence is premised here.
structure RootData (a:ℝ) where
  μ : Measure RootSpace
  prob : IsProbabilityMeasure μ
  gem : GemMarginal a μ
  conditional : ConditionalRoot μ
  mass : ∀ᵐ r ∂μ, (∀ i,0≤V r i ∧ V r i≤1) ∧ Summable (V r) ∧ (∑' i,V r i)=1 ∧ (∀ j,0<V r (J r j)) ∧ 0≤U r ∧ U r≤1
  ent_summable : ∀ᵐ r ∂μ,Summable (fun i=>entTerm (V r i))
  ent_int : Integrable (fun r=>entropy (V r)) μ
  ent_mean : (∫ r,entropy (V r) ∂μ)=1/gamma a
  square_int : Integrable (fun r=>∑' i,V r i^2) μ
  square_mean : (∫ r,∑' i,V r i^2 ∂μ)=gamma a/(gamma a+1)
  u_mean : (∫ r,U r ∂μ)=1/2
  coordinate_lln : ∀ᵐ r ∂μ,∀ i,Tendsto (fun m=>emp (J r) m i) atTop (𝓝 (V r i))
  loss_lln : ∀ᵐ r ∂μ,Tendsto (fun m=>average (J r) m loss (V r)) atTop (𝓝 (entropy (V r)))
  loss_int : ∀ j:ℕ,∀ t:ℝ,0<t→t<gamma a→Integrable (fun r=>Real.exp (t*loss (V r (J r j)))) μ
  loss_mean : ∀ j:ℕ,∀ t:ℝ,0<t→t<gamma a→(∫ r,Real.exp (t*loss (V r (J r j))) ∂μ)=gamma a/(gamma a-t)
attribute [instance] RootData.prob

def RootPrior : Prop := ∀ a:ℝ,admissible a→Nonempty (RootData a)

lemma prefix_meas {β:Type} [MeasurableSpace β] (m:ℕ) (F:(ℕ→ℕ)→β)
    (hf:∀ j k:(ℕ→ℕ),(∀ i<m,j i=k i)→F j=F k):Measurable (fun r:RootSpace=>F (J r)):=by
  let extend: (Fin m→ℕ)→ℕ→ℕ:=fun f i=>if h:i<m then f ⟨i,h⟩ else 0
  let pref:RootSpace→Fin m→ℕ:=fun r i=>J r i
  have Hp:Measurable pref:=measurable_pi_lambda _ (fun i=>measurable_J i)
  have Hf:Measurable (F∘extend):=measurable_of_countable _
  have HE:(fun r:RootSpace=>F (J r))=((F∘extend)∘pref):=by
    funext r; apply hf; intro i hi; simp [extend,pref,hi]
  rw [HE]; exact Hf.comp Hp
lemma occupied_congr {j k:ℕ→ℕ} {m:ℕ} (h:∀ i<m,j i=k i):occupied j m=occupied k m:=by
  unfold occupied; exact image_congr (fun i hi=>h i (mem_range.mp hi))
lemma count_congr {j k:ℕ→ℕ} {m:ℕ} (h:∀ i<m,j i=k i) (i:ℕ):count j m i=count k m i:=by
  unfold count; congr 1; ext l; by_cases hl:l<m
  · simp [hl,h l hl]
  · simp [hl]
lemma measurable_count (m i:ℕ):Measurable (fun r:RootSpace=>count (J r) m i):=prefix_meas m (fun j=>count j m i) (fun _ _ h=>count_congr h i)
lemma measurable_empEntropy (m:ℕ):Measurable (fun r:RootSpace=>empEntropy (J r) m):=by
  apply prefix_meas m (fun j=>empEntropy j m); intro j k h; unfold empEntropy emp
  rw [occupied_congr h]; exact sum_congr rfl (fun i _=>by rw [count_congr h i])
lemma measurable_entropy:Measurable (fun r:RootSpace=>entropy (V r)):=Measurable.tsum (fun i=>ent_cont.measurable.comp (measurable_V i))

-- Every finite empirical entropy has its own uniform exponential moment
-- bound derived from the exact finite Jensen inequality above.
theorem empirical_exp_bound {a:ℝ} (R:RootData a) {t:ℝ} (ht:0<t) (htg:t<gamma a) (m:ℕ):
    Integrable (fun r=>Real.exp (t*empEntropy (J r) m)) R.μ ∧
    (∫ r,Real.exp (t*empEntropy (J r) m) ∂R.μ)≤gamma a/(gamma a-t):=by
  by_cases hm:m=0
  · subst m; simp [empEntropy,occupied]
    have hp:0<gamma a-t:=by linarith
    exact (le_div_iff₀ hp).mpr (by linarith)
  have hm0:0<m:=Nat.pos_of_ne_zero hm
  let cross:RootSpace→ℝ:=fun r=>average (J r) m (fun x=>Real.exp (t*loss x)) (V r)
  have hc:Integrable cross R.μ:=by
    apply Integrable.div_const
    exact integrable_finsetSum _ (fun j _=>R.loss_int j t ht htg)
  have hpoint:∀ᵐ r ∂R.μ,Real.exp (t*empEntropy (J r) m)≤cross r:=by
    filter_upwards [R.mass] with r hr
    exact entropy_exp_le hm0 (fun i=>(hr.1 i).1) hr.2.1 hr.2.2.1 (fun j _=>hr.2.2.2.1 j) t ht.le
  have hi:Integrable (fun r=>Real.exp (t*empEntropy (J r) m)) R.μ:=by
    apply hc.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_empEntropy m))).aestronglyMeasurable
    filter_upwards [hpoint] with r hr; simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hr
  refine ⟨hi,(integral_mono_ae hi hc hpoint).trans_eq ?_⟩
  unfold cross average; rw [integral_div,integral_finsetSum _ (fun j _=>R.loss_int j t ht htg)]
  simp_rw [R.loss_mean _ t ht htg]
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem ae_entropy_limit {a:ℝ} (R:RootData a):∀ᵐ r ∂R.μ,Tendsto (fun m=>empEntropy (J r) m) atTop (𝓝 (entropy (V r))):=by
  filter_upwards [R.mass,R.ent_summable,R.coordinate_lln,R.loss_lln] with r h he hc hcross
  exact entropy_converges (fun i=>(h.1 i).1) h.2.1 h.2.2.1 h.2.2.2.1 he hc hcross
end SplitLimit
