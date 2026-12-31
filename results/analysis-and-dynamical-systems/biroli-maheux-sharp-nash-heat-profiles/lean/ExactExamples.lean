import CoinRealization
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace BM
theorem diag_time_inverse (a t : ℝ) (ha : 0<a) (ht : 0<t) :
    diagTime a (invScale 2 a t)=t := invScale_cancel (by norm_num) ha ht
theorem prod_time_inverse (a t : ℝ) (ha : 1<a) (ht : 0<t) :
    prodTime a (invScale (2*a) (a-1) t)=t :=
  invScale_cancel (by linarith) (by linarith) ht

theorem atomic_model_heat_any {a : ℝ} (ha : 0<a) (A : AtomicRealization a) :
    ∀ t>0, BddAbove (modelHeatSet A.M t) ∧ modelHeat A.M t=diagHeat a t := by
  intro t ht
  have hr : 0 < invScale 2 a t := invScale_pos (by norm_num) ht
  simpa only [diag_time_inverse a t ha ht] using atomic_model_heat ha A hr

theorem prod_summable_any {a : ℝ} (ha : 1<a) {t : ℝ} (ht : 0<t) :
    Summable (term a t) := by
  have hr : 0 < invScale (2*a) (a-1) t := invScale_pos (by linarith) ht
  simpa only [prod_time_inverse a t ha ht] using (prod_series_bound a _ 1 ha hr (by norm_num)).1

theorem coin_model_heat_any {a : ℝ} (ha : 1<a) {K : CoinFacts} (B : CoinRealization a K) :
    ∀ t>0, BddAbove (modelHeatSet B.M t) ∧ modelHeat B.M t=prodHeat a t :=
  fun t ht => coin_model_heat B t ht.le (prod_summable_any ha ht)

theorem diag_eventual_large (a : ℝ) (ha : 0<a) : ∀ᶠ t : ℝ in 𝓝[>]0, 1<diagHeat a t := by
  obtain ⟨c,hc,h⟩ := diag_lower_exp a (1/2) ha (by norm_num) (by norm_num)
  have he := (invScale_tends (c := 2) (a := a) (by norm_num) ha).eventually h
  filter_upwards [he,self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t h' ht
  change 0<t at ht
  let r := invScale 2 a t
  change c*Real.exp ((1-(1/2:ℝ))*r)≤diagLogHeat a (diagTime a r) at h'
  rw [←diag_time_inverse a t ha ht,diag_heat_exact a r ha (invScale_pos (by norm_num) ht)]
  exact Real.one_lt_exp_iff.2 ((mul_pos hc (Real.exp_pos _)).trans_le h')

theorem prod_eventual_large (a : ℝ) (ha : 1<a) : ∀ᶠ t : ℝ in 𝓝[>]0, 1<prodHeat a t := by
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
  change 0<t at ht
  have hs := prod_summable_any ha ht
  have hh := hs.sum_le_tsum {0} (fun i _ => Real.exp_nonneg _)
  have hp : 0<heatSeries a t := by
    unfold heatSeries
    exact (Real.exp_pos _).trans_le (by simpa [term] using hh)
  have h := (prod_log_comparison a t ht.le hs).1
  unfold prodHeat
  exact Real.one_lt_exp_iff.2 (by linarith)

theorem heat_order_of_limit {c : ℝ→ℝ} {γ k : ℝ} (hγ : 0<γ) (hk : 0<k)
    (hlarge : ∀ᶠ t : ℝ in 𝓝[>]0, 1<c t)
    (h : Tendsto (fun t : ℝ => Real.log (Real.log (c t))/t^(-γ)) (𝓝[>]0) (𝓝 k)) :
    SharpDoubleOrder γ c := by
  refine ⟨k/2,by positivity,2*k,by positivity,?_⟩
  filter_upwards [(tendsto_order.mp h).1 (k/2) (by linarith),(tendsto_order.mp h).2 (2*k) (by linarith),
    hlarge,self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t hlo hhi hc ht
  change 0<t at ht
  have hr := Real.rpow_pos_of_pos ht (-γ)
  have h1 := (lt_div_iff₀ hr).1 hlo
  have h2 := (div_lt_iff₀ hr).1 hhi
  have hlog : 0<Real.log (c t) := Real.log_pos hc
  constructor
  · have hh := Real.exp_le_exp.mpr h1.le
    rw [Real.exp_log hlog] at hh
    exact (Real.le_log_iff_exp_le (show 0<c t by linarith)).1 (by simpa only [mul_assoc] using hh)
  · have hh := Real.exp_le_exp.mpr h2.le
    rw [Real.exp_log hlog] at hh
    exact (Real.log_le_iff_le_exp (show 0<c t by linarith)).1 hh

theorem atomic_actual (a : ℝ) (ha : 0<a) (A : AtomicRealization a) :
    Ultracontractive A.M ∧ SharpNash a (modelNash A.M) ∧
    Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat A.M t))/t^(-a⁻¹))
      (𝓝[>]0) (𝓝 ((2:ℝ)^(-a⁻¹))) ∧ SharpDoubleOrder a⁻¹ (modelHeat A.M) := by
  have hh := atomic_model_heat_any ha A
  have hv : Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat A.M t))/t^(-a⁻¹))
      (𝓝[>]0) (𝓝 ((2:ℝ)^(-a⁻¹))) := by
    apply (atomic_sharpHeat a ha).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    rw [(hh t ht).2]
  have hl : ∀ᶠ t : ℝ in 𝓝[>]0, 1<modelHeat A.M t := by
    filter_upwards [diag_eventual_large a ha,self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t h ht
    rwa [(hh t ht).2]
  refine ⟨fun t ht => (hh t ht).1,?_,hv,heat_order_of_limit (inv_pos.mpr ha)
    (Real.rpow_pos_of_pos (by norm_num) _) hl hv⟩
  rw [atomic_model_nash A]
  exact atomic_sharpNash a ha

theorem product_actual (a : ℝ) (ha : 1<a) {K : CoinFacts} (B : CoinRealization a K) :
    Ultracontractive B.M ∧ ModelConservative B.M ∧ SharpNash a (modelNash B.M) ∧
    Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat B.M t))/t^(-(a-1)⁻¹))
      (𝓝[>]0) (𝓝 (prodAlpha a*(2*a)^(-(a-1)⁻¹))) ∧ SharpDoubleOrder (a-1)⁻¹ (modelHeat B.M) := by
  have hh := coin_model_heat_any ha B
  have hv : Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat B.M t))/t^(-(a-1)⁻¹))
      (𝓝[>]0) (𝓝 (prodAlpha a*(2*a)^(-(a-1)⁻¹))) := by
    apply (prod_sharpHeat a ha).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    rw [(hh t ht).2]
  have hl : ∀ᶠ t : ℝ in 𝓝[>]0, 1<modelHeat B.M t := by
    filter_upwards [prod_eventual_large a ha,self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t h ht
    rwa [(hh t ht).2]
  have hp : 0<prodAlpha a*(2*a)^(-(a-1)⁻¹) :=
    mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨fun t ht => (hh t ht).1,B.conservative,?_,hv,heat_order_of_limit (inv_pos.mpr (by linarith)) hp hl hv⟩
  rw [coin_model_nash B]
  exact prod_sharpNash K a (by linarith)

-- Precise classical existence statements used as explicit input, not axioms.
structure ClassicalConstructions where
  atomic : ∀ a : ℝ, 0<a → Nonempty (AtomicRealization a)
  coins : CoinFacts
  product : ∀ a : ℝ, 0<a → Nonempty (CoinRealization a coins)
  ground : GroundStateFacts

theorem original_iii (K : ClassicalConstructions) (γ : ℝ) (hγ : 0<γ) :
    ∃ M : FormModel ℕ, Ultracontractive M ∧ SharpNash γ⁻¹ (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) := by
  obtain ⟨A⟩ := K.atomic γ⁻¹ (inv_pos.mpr hγ)
  have h := atomic_actual γ⁻¹ (inv_pos.mpr hγ) A
  exact ⟨A.M,h.1,h.2.1,by simpa only [inv_inv] using h.2.2.2⟩

theorem original_iv (K : ClassicalConstructions) (γ : ℝ) (hγ : 0<γ) (hγ' : γ<1) :
    ∃ M : FormModel Omega, Ultracontractive M ∧ ModelConservative M ∧
      SharpNash γ⁻¹ (modelNash M) ∧ SharpDoubleOrder (γ/(1-γ)) (modelHeat M) := by
  have ha : 1<γ⁻¹ := by rw [←one_div]; exact (lt_div_iff₀ hγ).2 (by simpa using hγ')
  obtain ⟨B⟩ := K.product γ⁻¹ (inv_pos.mpr hγ)
  have h := product_actual γ⁻¹ ha B
  have he : (γ⁻¹-1)⁻¹=γ/(1-γ) := by field_simp [hγ.ne',show 1-γ≠0 by linarith] <;> ring
  exact ⟨B.M,h.1,h.2.1,h.2.2.1,by simpa only [he] using h.2.2.2.2⟩

theorem original_v (K : ClassicalConstructions) (γ : ℝ) (hγ : 0<γ) :
    ∃ M : FormModel Omega, Ultracontractive M ∧ ModelConservative M ∧
      SharpNash (1+γ⁻¹) (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) := by
  have hp := inv_pos.mpr hγ
  obtain ⟨B⟩ := K.product (1+γ⁻¹) (by linarith)
  have h := product_actual (1+γ⁻¹) (by linarith) B
  have he : (1+γ⁻¹-1)⁻¹=γ := by rw [add_sub_cancel_left,inv_inv]
  exact ⟨B.M,h.1,h.2.1,h.2.2.1,by simpa only [he] using h.2.2.2.2⟩

theorem original_H0 (K : ClassicalConstructions) :
    Tendsto (fun t : ℝ => H0 t/Real.exp (1/t-3)) (𝓝[>]0) (𝓝 1) := H0_small_time K.ground
end BM

