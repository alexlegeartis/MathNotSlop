import Multiplier
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section
variable {α:Type} [MeasurableSpace α]

lemma mult_qzero {μ:Measure α} [SigmaFinite μ] {r:ℝ} (hr:0≤r) {b:α→ℝ≥0} (hb:Measurable b)
    {K:ℝ≥0} (h:MultBound r 0 μ b K) : Bound 0 μ b K := by
  apply weak_zero_iff.mp
  intro c hc hn
  let E := {x | c<b x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hb
  obtain ⟨S,hS,hsub,hs,hfin⟩ := Measure.exists_subset_measure_lt_top hE (show (0:ℝ≥0∞)<μ E by exact pos_iff_ne_zero.mpr hn)
  let t:ℝ≥0 := (μ S).toNNReal
  have et : (t:ℝ≥0∞)=μ S := ENNReal.coe_toNNReal hfin.ne
  have tp : 0<t := by exact_mod_cast (show 0<(t:ℝ≥0∞) by rw [et]; exact hs)
  let f := indic S 1
  have H0 : Bound r μ f (t^r) := by
    unfold Bound f
    rw [L_indicator hr hS hs.ne',ENNReal.coe_one,one_mul,←et,ENNReal.coe_rpow_of_nonneg _ hr]
  have H := h f (measurable_indic hS 1) (t^r) (NNReal.rpow_pos tp) H0
  rw [add_zero] at H
  have low : L r μ (indic S c)≤L r μ (mulF b f) := by
    apply L_mono; intro x; by_cases hx:x∈S
    · simpa [f,mulF,indic,hx] using (show c<b x from hsub hx).le
    · simp [f,mulF,indic,hx]
  unfold Bound at H
  have HH := low.trans H
  rw [L_indicator hr hS hs.ne',←et,←ENNReal.coe_rpow_of_nonneg _ hr,←ENNReal.coe_mul,
      ENNReal.coe_le_coe] at HH
  rw [ENNReal.rpow_zero,mul_one]
  exact ENNReal.coe_le_coe.mpr (le_of_mul_le_mul_right HH (NNReal.rpow_pos tp))

lemma mult_rzero {μ:Measure α} {q:ℝ} {b:α→ℝ≥0} {K:ℝ≥0}
    (h:MultBound 0 q μ b K) : Bound q μ b K := by
  have H := h (fun _=>1) measurable_const 1 zero_lt_one
    (L_sup_bound.mpr (Eventually.of_forall (fun _=>le_rfl)))
  have e : mulF b (fun _=>1)=b := by funext x; simp [mulF]
  simpa [zero_add,e] using H

lemma mult_finite_restrict {μ:Measure α} {r q:ℝ} (hr:0<r) (hq:0<q)
    {b:α→ℝ≥0} (hb:Measurable b) {K:ℝ≥0} (h:MultBound r q μ b K)
    {E:Set α} (hE:MeasurableSet E) (hf: L q μ (E.indicator b)<∞) :
    Bound q μ (E.indicator b) K := by
  let g := E.indicator b
  let t := L q μ g
  have tf : t≠∞ := hf.ne
  by_cases tz:t=0
  · unfold Bound; change t≤_; rw [tz]; exact zero_le
  let T:ℝ≥0 := t.toNNReal
  have eT : (T:ℝ≥0∞)=t := ENNReal.coe_toNNReal tf
  have Tp:0<T := by exact_mod_cast (show 0<(T:ℝ≥0∞) by rw [eT]; exact pos_iff_ne_zero.mpr tz)
  let a := r/q
  have ap : 0<a := div_pos hr hq
  let f := powF g a
  have hfg : Measurable f := measurable_powF (hb.indicator hE) ap.le
  have B : Bound r μ f (T^a) := by
    unfold Bound f
    rw [L_pow hr.le ap,show r/a=q by dsimp [a]; field_simp,ENNReal.coe_rpow_of_nonneg _ ap.le,eT]
  have H := h f hfg (T^a) (NNReal.rpow_pos Tp) B
  have eq : mulF b f=powF g (1+a) := by
    funext x
    by_cases hx:x∈E
    · simp only [mulF,f,g,powF,Set.indicator_of_mem hx]
      rw [NNReal.rpow_add_of_nonneg _ zero_le_one ap.le,NNReal.rpow_one]
    · simp [mulF,f,g,powF,hx,NNReal.zero_rpow ap.ne',NNReal.zero_rpow (show 1+a≠0 by linarith)]
  unfold Bound at H
  rw [eq,L_pow (add_nonneg hr.le hq.le) (show 0<1+a by positivity),
    show (r+q)/(1+a)=q by dsimp [a]; field_simp; ring] at H
  change t^(1+a)≤_ at H
  rw [←eT,←ENNReal.coe_rpow_of_nonneg _ (by positivity : 0≤1+a),ENNReal.coe_le_coe,
    NNReal.rpow_add Tp.ne',NNReal.rpow_one] at H
  have ht := le_of_mul_le_mul_right H (NNReal.rpow_pos Tp)
  unfold Bound; change t≤_; rw [←eT]; exact ENNReal.coe_le_coe.mpr ht

lemma mult_positive {μ:Measure α} [SigmaFinite μ] {r q:ℝ} (hr:0<r) (hq:0<q)
    {b:α→ℝ≥0} (hb:Measurable b) {K:ℝ≥0} (h:MultBound r q μ b K) :
    Bound q μ b K := by
  let E (n:ℕ) := spanningSets μ n ∩ {x | b x≤(n:ℝ≥0)}
  have hE (n:ℕ) : MeasurableSet (E n) :=
    (measurableSet_spanningSets μ n).inter (measurableSet_le hb measurable_const)
  have finE (n:ℕ) : μ (E n)<∞ :=
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)
  have hmono : Monotone E := by
    intro n m hnm x hx
    refine ⟨monotone_spanningSets μ hnm hx.1,?_⟩
    exact (show b x≤(n:ℝ≥0) from hx.2).trans (by exact_mod_cast hnm)
  have hcover (x:α) : ∃ n:ℕ,x∈E n := by
    have hx : x∈⋃ n:ℕ,spanningSets μ n := by rw [iUnion_spanningSets]; trivial
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m,hm⟩:=exists_nat_ge (b x)
    refine ⟨max n m,monotone_spanningSets μ (le_max_left _ _) hn,hm.trans ?_⟩
    exact_mod_cast le_max_right n m
  have hfinite (n:ℕ) : L q μ ((E n).indicator b)<∞ := by
    by_cases hn:μ (E n)=0
    · rw [L_integral hq]
      have hzero : (∫⁻ x, (((E n).indicator b x:ℝ≥0):ℝ≥0∞)^(1/q) ∂μ)=0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        have hAE : ∀ᵐ x ∂μ,x∉ E n := by simpa [ae_iff] using hn
        filter_upwards [hAE] with x hx
        simp [hx,hq]
      rw [hzero,ENNReal.zero_rpow_of_pos hq]
      exact ENNReal.zero_lt_top
    · have hN : L q μ ((E n).indicator b)≤L q μ (indic (E n) (n:ℝ≥0)) := by
        apply L_mono; intro x; by_cases hx:x∈E n
        · simpa [indic,hx] using hx.2
        · simp [indic,hx]
      rw [L_indicator hq.le (hE n) hn] at hN
      exact hN.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le (finE n).ne))
  let F (n:ℕ) (x:α) : ℝ≥0∞ := (((E n).indicator b x:ℝ≥0):ℝ≥0∞)^(1/q)
  have mF (n:ℕ) : Measurable (F n) :=
    ENNReal.continuous_rpow_const.measurable.comp (hb.indicator (hE n)).coe_nnreal_ennreal
  have moF : Monotone F := by
    intro n m hnm x
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
    by_cases hx:x∈E n
    · simp [hx,hmono hnm hx]
    · simp [hx]
  have eF : (fun x=>(b x:ℝ≥0∞)^(1/q))=⨆ n,F n := by
    funext x
    rw [iSup_apply]
    apply le_antisymm
    · obtain ⟨n,hn⟩:=hcover x
      exact le_iSup_of_le n (by simp [F,hn])
    · apply iSup_le; intro n
      apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
      by_cases hx:x∈E n <;> simp [hx]
  have localB (n:ℕ) := mult_finite_restrict hr hq hb h (hE n) (hfinite n)
  unfold Bound at localB ⊢
  simp_rw [L_integral hq] at localB
  rw [L_integral hq,eF]
  rw [show (⨆ n,F n)=(fun x=>⨆ n,F n x) by funext x; rw [iSup_apply],lintegral_iSup mF moF]
  apply (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hq)).1
  rw [←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one]
  apply iSup_le; intro n
  have H := (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hq)).2 (localB n)
  rw [←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one] at H
  exact H

theorem multiplier_direct : BanachMultiplierPrior := by
  intro α _ μ _ r q hr hq _ b hb K H
  rcases hr.eq_or_lt with he|hrp
  · rw [←he] at H
    exact mult_rzero H
  · rcases hq.eq_or_lt with he|hqp
    · rw [←he] at H ⊢
      exact mult_qzero hr hb H
    · exact mult_positive hrp hqp hb H

end
end Carlson
