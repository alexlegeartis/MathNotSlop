import Root

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

def KernelOK {A:Type} [MeasurableSpace A] (κ:RootSpace→ℕ→Measure A):Prop:=
    (∀ r i,IsProbabilityMeasure (κ r i)) ∧ ∀ i B,MeasurableSet B→Measurable (fun r=>κ r i B)

def CondProduct {A:Type} [MeasurableSpace A] (μ:Measure RootSpace)
    (κ:RootSpace→ℕ→Measure A) (joint:Measure (RootSpace×(ℕ→A))):Prop:=
    IsProbabilityMeasure joint ∧ Measure.map Prod.fst joint=μ ∧
    ∀ D:Set RootSpace,MeasurableSet D→∀ s:Finset ℕ,∀ B:ℕ→Set A,(∀ i,MeasurableSet (B i))→
      joint {w|w.1∈D ∧ ∀ i∈s,w.2 i∈B i} = ∫⁻ r in D,∏ i∈s,κ r i (B i) ∂μ

def kernelOf {d:ℕ} (P:ℕ→Law d) (k:RootSpace→ℕ→ℕ):RootSpace→ℕ→Measure (E d):=fun r i=>(P (k r i)).μ
lemma kernelOf_ok {d:ℕ} (P:ℕ→Law d) (k:RootSpace→ℕ→ℕ) (hk:∀ i,Measurable (fun r=>k r i)):KernelOK (kernelOf P k):=by
  refine ⟨fun _ _=>Law.prob _,?_⟩
  intro i B hB; exact (measurable_of_countable (fun n:ℕ=>(P n).μ B)).comp (hk i)

def coeffEnergy (a:RootSpace→ℕ→ℝ) (r:RootSpace):ℝ:=∑' i,a r i^2
structure CoeffOK (μ:Measure RootSpace) (a:RootSpace→ℕ→ℝ):Prop where
  meas : ∀ i,Measurable (fun r=>a r i)
  summable : ∀ᵐ r ∂μ,Summable (fun i=>a r i^2)
  energy_int : Integrable (coeffEnergy a) μ

lemma coeff_diff_ok {μ:Measure RootSpace} {a b:RootSpace→ℕ→ℝ} (ha:CoeffOK μ a) (hb:CoeffOK μ b):
    CoeffOK μ (fun r i=>a r i-b r i):=by
  have H (r:RootSpace) (i:ℕ):(a r i-b r i)^2≤2*(a r i^2+b r i^2):=by nlinarith [sq_nonneg (a r i+b r i)]
  have HS:∀ᵐ r ∂μ,Summable (fun i=>(a r i-b r i)^2):=by
    filter_upwards [ha.summable,hb.summable] with r h1 h2
    exact Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (H r) ((h1.add h2).mul_left 2)
  refine ⟨fun i=>(ha.meas i).sub (hb.meas i),HS,?_⟩
  have hm:Measurable (coeffEnergy (fun r i=>a r i-b r i)):=Measurable.tsum (fun i=>((ha.meas i).sub (hb.meas i)).pow_const 2)
  apply ((ha.energy_int.add hb.energy_int).const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [ha.summable,hb.summable,HS] with r h1 h2 h3
  rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun _=>sq_nonneg _))]
  change ∑' i,(a r i-b r i)^2≤2*((∑' i,a r i^2)+∑' i,b r i^2)
  exact (h3.tsum_le_tsum (H r) ((h1.add h2).mul_left 2)).trans_eq (by rw [tsum_mul_left,h1.tsum_add h2])

-- A generic measurable transformed child, uniformly square integrable and
-- centered for each conditional distribution; no tree-specific information.
def childMoment {A:Type} [MeasurableSpace A] {d:ℕ} (κ:RootSpace→ℕ→Measure A) (F:A→E d) (r:RootSpace) (i:ℕ):ℝ:=∫ x,‖F x‖^2 ∂κ r i
structure ChildOK {A:Type} [MeasurableSpace A] {d:ℕ} (κ:RootSpace→ℕ→Measure A) (F:A→E d) : Prop where
  meas : Measurable F
  center : ∀ r i,Integrable F (κ r i) ∧ (∫ x,F x ∂κ r i)=0
  second : ∀ r i,Integrable (fun x=>‖F x‖^2) (κ r i)
  moment_meas : ∀ i,Measurable (fun r=>childMoment κ F r i)
  uniform : ∃ M:ℝ,0≤M ∧ ∀ r i,childMoment κ F r i≤M
lemma childMoment_nonneg {A:Type} [MeasurableSpace A] {d:ℕ} (κ:RootSpace→ℕ→Measure A) (F:A→E d) (r:RootSpace) (i:ℕ):0≤childMoment κ F r i:=integral_nonneg (fun _=>sq_nonneg _)

def finiteSum {A:Type} {d:ℕ} (a:RootSpace→ℕ→ℝ) (F:A→E d) (s:Finset ℕ) (w:RootSpace×(ℕ→A)):E d:=∑ i∈s,a w.1 i • F (w.2 i)
def scalarSum {A:Type} [MeasurableSpace A] {d:ℕ} (a:RootSpace→ℕ→ℝ) (κ:RootSpace→ℕ→Measure A) (F:A→E d) (s:Finset ℕ) (r:RootSpace):ℝ:=∑ i∈s,(a r i)^2*childMoment κ F r i
def scalarTotal {A:Type} [MeasurableSpace A] {d:ℕ} (a:RootSpace→ℕ→ℝ) (κ:RootSpace→ℕ→Measure A) (F:A→E d) (r:RootSpace):ℝ:=∑' i,(a r i)^2*childMoment κ F r i

-- Classical conditional product existence/uniqueness and finite Fubini
-- identities only. No countable contraction, no modal or tree limit.
-- Kallenberg, Foundations of Modern Probability, kernels/randomization,
-- extension theorem; ordinary conditional independence and orthogonality.
structure ProductFacts : Prop where
  exists_product : ∀ {A:Type} [MeasurableSpace A] [StandardBorelSpace A] (μ:Measure RootSpace),IsProbabilityMeasure μ→
    ∀ κ:RootSpace→ℕ→Measure A,KernelOK κ→∃ joint,CondProduct μ κ joint
  unique_product : ∀ {A:Type} [MeasurableSpace A] (μ:Measure RootSpace) (κ:RootSpace→ℕ→Measure A) (joint joint':Measure (RootSpace×(ℕ→A))),
    CondProduct μ κ joint→CondProduct μ κ joint'→joint=joint'
  project : ∀ {A B:Type} [MeasurableSpace A] [MeasurableSpace B] (μ:Measure RootSpace) (κ:RootSpace→ℕ→Measure A) (joint:Measure (RootSpace×(ℕ→A))),CondProduct μ κ joint→
    ∀ F:A→B,Measurable F→CondProduct μ (fun r i=>Measure.map F (κ r i)) (Measure.map (fun w:RootSpace×(ℕ→A)=>(w.1,fun i=>F (w.2 i))) joint)
  pullback_ok : ∀ {A B:Type} [MeasurableSpace A] [MeasurableSpace B] {d:ℕ} (μ:Measure A) (F:A→B),Measurable F→∀ f:B→E d,L2OK (Measure.map F μ) f→L2OK μ (f∘F)
  pullback_limit : ∀ {A B:Type} [MeasurableSpace A] [MeasurableSpace B] {d:ℕ} (μ:Measure A) (F:A→B),Measurable F→∀ (f:ℕ→B→E d) (g:B→E d),L2Limit (Measure.map F μ) f g→L2Limit μ (fun n=>f n∘F) (g∘F)
  pullback_norm : ∀ {A B:Type} [MeasurableSpace A] [MeasurableSpace B] {d:ℕ} (μ:Measure A) (F:A→B),Measurable F→∀ f:B→E d,L2OK (Measure.map F μ) f→L2norm μ (f∘F)=L2norm (Measure.map F μ) f
  pullback_mean : ∀ {A B:Type} [MeasurableSpace A] [MeasurableSpace B] {d:ℕ} (μ:Measure A) (F:A→B),Measurable F→∀ f:B→E d,L2OK (Measure.map F μ) f→(∫ w,f (F w) ∂μ)=(∫ w,f w ∂(Measure.map F μ))
  map_comp_ae : ∀ {A B C:Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {μ:Measure A} {F:A→B} {g:B→C},Measurable F→AEMeasurable g (Measure.map F μ)→Measure.map (g∘F) μ=Measure.map g (Measure.map F μ)
  finite_variance : ∀ {A:Type} [MeasurableSpace A] {d:ℕ} (μ:Measure RootSpace) (κ:RootSpace→ℕ→Measure A) (joint:Measure (RootSpace×(ℕ→A))),CondProduct μ κ joint→
    ∀ (a:RootSpace→ℕ→ℝ) (F:A→E d),CoeffOK μ a→ChildOK κ F→∀ s:Finset ℕ,
      L2OK joint (finiteSum a F s) ∧ (∫ w,finiteSum a F s w ∂joint)=0 ∧
      L2norm joint (finiteSum a F s)=Real.sqrt (∫ r,scalarSum a κ F s r ∂μ)

lemma scalar_integrable {A:Type} [MeasurableSpace A] {d:ℕ} {μ:Measure RootSpace} {κ:RootSpace→ℕ→Measure A}
    {a:RootSpace→ℕ→ℝ} {F:A→E d} (ha:CoeffOK μ a) (hf:ChildOK κ F):
    Integrable (scalarTotal a κ F) μ ∧ ∀ s:Finset ℕ,Integrable (scalarSum a κ F s) μ:=by
  obtain ⟨M,hM,H⟩:=hf.uniform
  have hsum:∀ᵐ r ∂μ,Summable (fun i=>(a r i)^2*childMoment κ F r i):=by
    filter_upwards [ha.summable] with r hr
    exact Summable.of_nonneg_of_le (fun i=>mul_nonneg (sq_nonneg _) (childMoment_nonneg κ F r i))
      (fun i=>mul_le_mul_of_nonneg_left (H r i) (sq_nonneg _)) (hr.mul_right M)
  have hmeas (i:ℕ):Measurable (fun r=>(a r i)^2*childMoment κ F r i):=(ha.meas i |>.pow_const 2).mul (hf.moment_meas i)
  have H0:Integrable (scalarTotal a κ F) μ:=by
    apply (ha.energy_int.mul_const M).mono' (Measurable.tsum hmeas).aestronglyMeasurable
    filter_upwards [ha.summable,hsum] with r hr hs
    rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun i=>mul_nonneg (sq_nonneg _) (childMoment_nonneg κ F r i)))]
    exact (hs.tsum_le_tsum (fun i=>mul_le_mul_of_nonneg_left (H r i) (sq_nonneg _)) (hr.mul_right M)).trans_eq (tsum_mul_right)
  refine ⟨H0,?_⟩; intro s
  apply H0.mono' (Finset.measurable_sum _ (fun i _=>hmeas i)).aestronglyMeasurable
  filter_upwards [hsum] with r hr
  unfold scalarTotal
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (childMoment_nonneg κ F r i)))]
  exact hr.sum_le_tsum _ (fun i _=>mul_nonneg (sq_nonneg _) (childMoment_nonneg κ F r i))
end SplitLimit
