import Tests
import WeakSplit
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section

variable {α:Type} [MeasurableSpace α]
/-- Distribution-function weak norm. When d=0 omit null levels, making it
exactly the essential supremum convention. -/
def WeakBound (d:ℝ) (μ:Measure α) (b:α→ℝ≥0) (K:ℝ≥0) : Prop :=
  ∀ c:ℝ≥0,0<c → μ {x | c<b x}≠0 → (c:ℝ≥0∞)*(μ {x | c<b x})^d≤(K:ℝ≥0∞)
def Weak (d:ℝ) (μ:Measure α) (b:α→ℝ≥0) : Prop := ∃ K:ℝ≥0, WeakBound d μ b K

lemma weak_necessity {p:Params} {μ:Measure α} [SigmaFinite μ] {b:α→ℝ≥0} {hb:Measurable b}
    {K:ℝ≥0} (h:TestBound p μ (unitWeights b hb) K) : WeakBound p.dq μ b K := by
  intro c hc hnonnull
  let E := {x | c<b x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hb
  have subtest (S:Set α) (hS:MeasurableSet S) (hsub:S⊆E) (hpos:μ S≠0) (hfin:μ S<∞) :
      (c:ℝ≥0∞)*(μ S)^p.dq≤(K:ℝ≥0∞) := by
    have H := indicator_test h hS hpos hfin.ne (fun x hx=> (hsub hx).le) (by simp [unitWeights]) (by simp [unitWeights])
    have he : (((c*(μ S).toNNReal^p.dq):ℝ≥0):ℝ≥0∞)≤(K:ℝ≥0∞) := ENNReal.coe_le_coe.mpr H
    simpa [ENNReal.coe_rpow_of_nonneg _ p.dq_nonneg,ENNReal.coe_toNNReal hfin.ne] using he
  rcases p.dq_nonneg.eq_or_lt with he|he
  · obtain ⟨S,hS,hsub,hpos,hfin⟩:=Measure.exists_subset_measure_lt_top hE (show (0:ℝ≥0∞)<μ E by exact pos_iff_ne_zero.mpr hnonnull)
    have h' := subtest S hS hsub hpos.ne' hfin
    simpa [←he] using h'
  · by_contra! hbad
    let r:ℝ≥0∞ := ((K:ℝ≥0∞)/(c:ℝ≥0∞))^(1/p.dq)
    have hcr : (c:ℝ≥0∞)≠0 := by exact_mod_cast hc.ne'
    have hr : r<μ E := by
      apply (ENNReal.rpow_lt_rpow_iff he).mp
      unfold r
      rw [←ENNReal.rpow_mul,show (1/p.dq)*p.dq=1 by field_simp,ENNReal.rpow_one]
      exact (ENNReal.div_lt_iff (Or.inl hcr) (Or.inl ENNReal.coe_ne_top)).2 (by simpa [mul_comm] using hbad)
    obtain ⟨S,hS,hsub,hgt,hfin⟩ := Measure.exists_subset_measure_lt_top hE hr
    have hpos : μ S≠0 := (zero_le.trans_lt hgt).ne'
    have hh := subtest S hS hsub hpos hfin
    have hh' := (ENNReal.rpow_lt_rpow_iff he).2 hgt
    dsimp [r] at hh'
    rw [←ENNReal.rpow_mul,show (1/p.dq)*p.dq=1 by field_simp,ENNReal.rpow_one] at hh'
    exact (not_lt_of_ge hh) (by simpa [mul_comm] using (ENNReal.div_lt_iff (Or.inl hcr) (Or.inl ENNReal.coe_ne_top)).1 hh')

/-- Decreasing rearrangement, using the usual generalized inverse. -/
def rearr (μ:Measure α) (f:α→ℝ≥0) (t:ℝ) : ℝ≥0∞ :=
  sInf {c:ℝ≥0∞ | μ {x | c<(f x:ℝ≥0∞)} ≤ ENNReal.ofReal t}

/-- The classical Hardy–Littlewood rearrangement inequality and the elementary
Chebyshev/generalized-inverse estimates. No Carlson bound or integral split occurs here. -/
structure RearrangePrior : Prop where
  hl : ∀ {α:Type} [MeasurableSpace α] (μ:Measure α) [SigmaFinite μ]
    (b h:α→ℝ≥0), Measurable b → Measurable h → ∀ e:ℝ,0<e →
    (∫⁻ x, ((b x*h x:ℝ≥0):ℝ≥0∞)^e ∂μ) ≤
      ∫⁻ t in Ioi (0:ℝ), (rearr μ b t*rearr μ h t)^e ∂volume
  strong : ∀ {α:Type} [MeasurableSpace α] (μ:Measure α) [SigmaFinite μ]
    (f:α→ℝ≥0), Measurable f → ∀ d:ℝ,0≤d → ∀ H:ℝ≥0, Bound d μ f H →
      ∀ t:ℝ,0<t → rearr μ f t≤(H:ℝ≥0∞)*(ENNReal.ofReal t)^(-d)
  weak : ∀ {α:Type} [MeasurableSpace α] (μ:Measure α) [SigmaFinite μ]
    (f:α→ℝ≥0), Measurable f → ∀ d:ℝ,0≤d → ∀ H:ℝ≥0, WeakBound d μ f H →
      ∀ t:ℝ,0<t → rearr μ f t≤(H:ℝ≥0∞)*(ENNReal.ofReal t)^(-d)

lemma power_major {d q r t:ℝ} (hd:0<d) (ht:0<t) (K H:ℝ≥0) {u v:ℝ≥0∞}
    (hu:u≤(K:ℝ≥0∞)*(ENNReal.ofReal t)^(-q)) (hv:v≤(H:ℝ≥0∞)*(ENNReal.ofReal t)^(-r)) :
    (u*v)^(1/d) ≤ ENNReal.ofReal ((K:ℝ)^(1/d)*(H:ℝ)^(1/d)*t^(-(q+r)/d)) := by
  refine (ENNReal.rpow_le_rpow (mul_le_mul' hu hv) (one_div_nonneg.mpr hd.le)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos ht,ENNReal.ofReal_rpow_of_pos ht]
  simp only [← ENNReal.ofReal_coe_nnreal]
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hd.le)]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_mul ht.le,←Real.rpow_mul ht.le]
  rw [show -(q+r)/d=(-q)*(1/d)+(-r)*(1/d) by ring,Real.rpow_add ht]
  ring

lemma split_lintegral (g:ℝ→ℝ≥0∞) {T a0 a1 U0 U1:ℝ} (hT:0<T)
    (ha0:a0< -1) (ha1:-1<a1) (hU0:0≤U0) (hU1:0≤U1)
    (h0:∀ t∈Ioi T,g t≤ENNReal.ofReal (U0*t^a0))
    (h1:∀ t∈Ioc 0 T,g t≤ENNReal.ofReal (U1*t^a1)) :
    (∫⁻ t in Ioi (0:ℝ),g t ∂volume)≤ENNReal.ofReal
      (U1*(∫ t in Ioc (0:ℝ) T,t^a1)+U0*(∫ t in Ioi T,t^a0)) := by
  have hInt0 := (integrableOn_Ioi_rpow_of_lt ha0 hT).const_mul U0
  have hInt1 : IntegrableOn (fun t:ℝ=>U1*t^a1) (Ioc 0 T) :=
    ((intervalIntegral.intervalIntegrable_rpow' ha1 (a:=0) (b:=T)).1).const_mul U1
  have nn0 : 0 ≤ᵐ[volume.restrict (Ioi T)] fun t=>U0*t^a0 := by
    change ∀ᵐ t ∂volume.restrict (Ioi T),0≤U0*t^a0
    rw [ae_restrict_iff' measurableSet_Ioi]; exact Eventually.of_forall (fun t ht=>mul_nonneg hU0 (Real.rpow_nonneg (hT.trans ht).le _))
  have nn1 : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] fun t=>U1*t^a1 := by
    change ∀ᵐ t ∂volume.restrict (Ioc 0 T),0≤U1*t^a1
    rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall (fun t ht=>mul_nonneg hU1 (Real.rpow_nonneg ht.1.le _))
  have L0 := setLIntegral_mono' (μ:=volume) measurableSet_Ioi h0
  have L1 := setLIntegral_mono' (μ:=volume) measurableSet_Ioc h1
  rw [←ofReal_integral_eq_lintegral_ofReal hInt0 nn0,integral_const_mul] at L0
  rw [←ofReal_integral_eq_lintegral_ofReal hInt1 nn1,integral_const_mul] at L1
  have hR0 : 0≤U0*(∫ t in Ioi T,t^a0) := by
    rw [←integral_const_mul]; exact integral_nonneg_of_ae nn0
  have hR1 : 0≤U1*(∫ t in Ioc (0:ℝ) T,t^a1) := by
    rw [←integral_const_mul]; exact integral_nonneg_of_ae nn1
  calc
    _ = ∫⁻ t in Ioc 0 T ∪ Ioi T,g t ∂volume := by rw [Ioc_union_Ioi_eq_Ioi hT.le]
    _ ≤ _ := (lintegral_union_le g (Ioc 0 T) (Ioi T)).trans (by rw [ENNReal.ofReal_add hR1 hR0]; exact add_le_add L1 L0)

def weakConstant (p:Params) : ℝ≥0 :=
  (p.d/(p.θ*(p.d0-p.d1)) + p.d/((1-p.θ)*(p.d0-p.d1))).toNNReal^p.d
lemma weak_suff_ordered_const (rp:RearrangePrior) {p:Params} (ho:p.d1<p.d0)
    {μ:Measure α} [SigmaFinite μ] {b:α→ℝ≥0} (hb:Measurable b) {K:ℝ≥0}
    (hw:WeakBound p.dq μ b K) : TestBound p μ (unitWeights b hb) (K*weakConstant p) := by
  have hd : 0<p.d := by
    have h0 := mul_pos p.θ_pos (p.d1_nonneg.trans_lt ho)
    have h1 := mul_nonneg (sub_nonneg.mpr p.θ_lt.le) p.d1_nonneg
    linarith [p.q_nonneg]
  let C := p.d/(p.θ*(p.d0-p.d1)) + p.d/((1-p.θ)*(p.d0-p.d1))
  have hC : 0<C := add_pos (div_pos hd (mul_pos p.θ_pos (sub_pos.mpr ho))) (div_pos hd (mul_pos (sub_pos.mpr p.θ_lt) (sub_pos.mpr ho)))
  unfold weakConstant
  change TestBound p μ (unitWeights b hb) (K*C.toNNReal^p.d)
  intro f hf H0 H1 hH0 hH1 h0 h1
  have ef : mulF (fun _ : α=>1) f=f := by funext x; simp [mulF]
  have h0' : Bound p.d0 μ f H0 := by simpa [unitWeights,ef] using h0
  have h1' : Bound p.d1 μ f H1 := by simpa [unitWeights,ef] using h1
  let T := ((H0:ℝ)/(H1:ℝ))^(1/(p.d0-p.d1))
  have hT : 0<T := by unfold T; positivity
  let a0 := -(p.dq+p.d0)/p.d
  let a1 := -(p.dq+p.d1)/p.d
  have ha0 : a0 < -1 := by dsimp [a0]; apply (div_lt_iff₀ hd).2; unfold Params.dq; nlinarith [mul_pos (sub_pos.mpr p.θ_lt) (sub_pos.mpr ho)]
  have ha1 : -1 < a1 := by dsimp [a1]; apply (lt_div_iff₀ hd).2; unfold Params.dq; nlinarith [mul_pos p.θ_pos (sub_pos.mpr ho)]
  have gbound0 (t:ℝ) (ht:t∈Ioi T) := power_major hd (hT.trans ht) K H0
      (rp.weak μ b hb _ p.dq_nonneg K hw t (hT.trans ht)) (rp.strong μ f hf _ p.d0_nonneg H0 h0' t (hT.trans ht))
  have gbound1 (t:ℝ) (ht:t∈Ioc (0:ℝ) T) := power_major hd ht.1 K H1
      (rp.weak μ b hb _ p.dq_nonneg K hw t ht.1) (rp.strong μ f hf _ p.d1_nonneg H1 h1' t ht.1)
  have hl := rp.hl μ b f hb hf (1/p.d) (one_div_pos.mpr hd)
  have hi := hl.trans (split_lintegral _ hT ha0 ha1 (by positivity : 0≤(K:ℝ)^(1/p.d)*(H0:ℝ)^(1/p.d))
    (by positivity : 0≤(K:ℝ)^(1/p.d)*(H1:ℝ)^(1/p.d)) gbound0 gbound1)
  have he := WeakSplit.split (show 0<(H0:ℝ) from hH0) (show 0<(H1:ℝ) from hH1) hd ho p.θ_pos p.θ_lt
      (show p.d=p.θ*p.d0+(1-p.θ)*p.d1+p.dq by unfold Params.dq; ring)
  change (H1:ℝ)^(1/p.d)*(∫ t in Ioc 0 T,t^a1)+(H0:ℝ)^(1/p.d)*(∫ t in Ioi T,t^a0)=C*((H0:ℝ)^(p.θ/p.d)*(H1:ℝ)^((1-p.θ)/p.d)) at he
  rw [show ((K:ℝ)^(1/p.d)*(H1:ℝ)^(1/p.d))*(∫ t in Ioc 0 T,t^a1)+
      ((K:ℝ)^(1/p.d)*(H0:ℝ)^(1/p.d))*(∫ t in Ioi T,t^a0) =
        (K:ℝ)^(1/p.d)*((H1:ℝ)^(1/p.d)*(∫ t in Ioc 0 T,t^a1)+(H0:ℝ)^(1/p.d)*(∫ t in Ioi T,t^a0)) by ring,he] at hi
  unfold Bound
  rw [L_integral hd]
  refine (ENNReal.rpow_le_rpow hi hd.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le,←ENNReal.ofReal_coe_nnreal]
  congr 1
  simp only [NNReal.coe_mul,NNReal.coe_rpow,Real.toNNReal_of_nonneg hC.le]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hC.le (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  simp only [←Real.rpow_mul (by positivity : 0≤(K:ℝ)),←Real.rpow_mul (by positivity : 0≤(H0:ℝ)),←Real.rpow_mul (by positivity : 0≤(H1:ℝ))]
  rw [show (1/p.d)*p.d=1 by field_simp,show (p.θ/p.d)*p.d=p.θ by field_simp,show ((1-p.θ)/p.d)*p.d=1-p.θ by field_simp,Real.rpow_one]
  change (K:ℝ)*(C^p.d*((H0:ℝ)^p.θ*(H1:ℝ)^(1-p.θ)))=(K:ℝ)*C^p.d*(H0:ℝ)^p.θ*(H1:ℝ)^(1-p.θ)
  ring

lemma weak_suff_ordered (rp:RearrangePrior) {p:Params} (ho:p.d1<p.d0)
    {μ:Measure α} [SigmaFinite μ] {b:α→ℝ≥0} (hb:Measurable b) {K:ℝ≥0}
    (hw:WeakBound p.dq μ b K) : Holds p μ (unitWeights b hb) :=
    ⟨K*weakConstant p,weak_suff_ordered_const rp ho hb hw⟩

lemma weak_zero_iff {μ:Measure α} {b:α→ℝ≥0} {K:ℝ≥0} : WeakBound 0 μ b K ↔ Bound 0 μ b K := by
  constructor
  · intro h
    by_contra! hbad
    unfold Bound at hbad
    obtain ⟨c,hc,hc'⟩:=exists_between (lt_of_not_ge hbad)
    have hct:c≠∞ := (hc'.trans_le le_top).ne
    let v := c.toNNReal
    have hv : (v:ℝ≥0∞)=c := ENNReal.coe_toNNReal hct
    have vp : 0<v := by apply pos_iff_ne_zero.mpr; intro he; rw [←hv,he,ENNReal.coe_zero] at hc; exact (not_lt_of_ge zero_le hc)
    have he : μ {x | v<b x}=0 := by
      by_contra! hn
      have H:=h v vp hn
      rw [ENNReal.rpow_zero,mul_one,hv] at H
      exact (not_le_of_gt hc) H
    have hAE : ∀ᵐ x ∂μ,b x≤v := by rw [ae_iff]; simpa [not_le] using he
    have hHv:Bound 0 μ b v:=L_sup_bound.mpr hAE
    unfold Bound at hHv
    exact (not_le_of_gt hc') (hv ▸ hHv)
  · intro h c hc hn
    rw [ENNReal.rpow_zero,mul_one]
    by_contra! ht
    have ht' : K<c := ENNReal.coe_lt_coe.mp ht
    have he := L_sup_bound.mp h
    apply hn
    have HE : ∀ᵐ x ∂μ, ¬ c<b x := he.mono (fun _ hx=>not_lt_of_ge (hx.trans ht'.le))
    simpa [ae_iff] using HE

def swap (p:Params) : Params where
  θ:=1-p.θ; d:=p.d; d0:=p.d1; d1:=p.d0
  θ_pos:=sub_pos.mpr p.θ_lt
  θ_lt:=by linarith [p.θ_pos]
  d0_nonneg:=p.d1_nonneg; d1_nonneg:=p.d0_nonneg
  q_nonneg:=by nlinarith [p.q_nonneg]
lemma swap_dq (p:Params) : (swap p).dq=p.dq := by unfold swap Params.dq; ring
lemma swap_unit_const {p:Params} {μ:Measure α} {b:α→ℝ≥0} (hb:Measurable b) {A:ℝ≥0} :
    TestBound (swap p) μ (unitWeights b hb) A → TestBound p μ (unitWeights b hb) A := by
  intro hA
  intro f hf H0 H1 h0 h1 B0 B1
  have H := hA f hf H1 H0 h1 h0 B1 B0
  simp only [swap,show 1-(1-p.θ)=p.θ by ring] at H
  simpa [mul_assoc,mul_left_comm,mul_comm] using H
lemma swap_unit {p:Params} {μ:Measure α} {b:α→ℝ≥0} (hb:Measurable b) :
    Holds (swap p) μ (unitWeights b hb) → Holds p μ (unitWeights b hb) := by
  rintro ⟨A,hA⟩
  exact ⟨A,swap_unit_const hb hA⟩
lemma weak_suff (rp:RearrangePrior) {p:Params} (hn:p.d0≠p.d1)
    {μ:Measure α} [SigmaFinite μ] {b:α→ℝ≥0} (hb:Measurable b) :
    Weak p.dq μ b → Holds p μ (unitWeights b hb) := by
  rintro ⟨K,hK⟩
  rcases lt_or_gt_of_ne hn with hl|hg
  · apply swap_unit hb
    apply weak_suff_ordered rp (show (swap p).d1<(swap p).d0 from hl) hb
    rw [swap_dq]; exact hK
  · exact weak_suff_ordered rp hg hb hK

theorem unequal_fixed (rp:RearrangePrior) (p:Params) (μ:Measure α) [SigmaFinite μ] (w:Weights α) (h:p.d0≠p.d1) :
    Holds p μ w ↔ Weak p.dq (densityMeasure p μ w) (weakB p w) := by
  letI : SigmaFinite (densityMeasure p μ w) := by unfold densityMeasure; infer_instance
  rw [weak_normalize p μ w h]
  constructor
  · rintro ⟨K,hK⟩; refine ⟨K,weak_necessity hK⟩
  · exact weak_suff rp h (weakB_measurable p w)

end
end Carlson
