import Background
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace BM
theorem exact_atomic_limit_literal (K : GeneralConstructionFacts) (a : ℝ) (ha : 0<a) :
    ∃ M : FormModel ℕ, M.μ=atomMeasure ∧ Ultracontractive M ∧ SharpNash a (modelNash M) ∧
      Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat M t))/(2*t)^(-a⁻¹)) (𝓝[>]0) (𝓝 1) := by
  obtain ⟨M,hμ,hU,hN,h⟩ := exact_atomic_endpoint K a ha
  refine ⟨M,hμ,hU,hN,?_⟩
  have hp : 0<(2:ℝ)^(-a⁻¹) := Real.rpow_pos_of_pos (by norm_num) _
  have hh := h.div_const ((2:ℝ)^(-a⁻¹))
  rw [div_self hp.ne'] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
  change 0<t at ht
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) ht.le]
  ring

theorem exact_product_limit_literal (K : GeneralConstructionFacts) (a : ℝ) (ha : 1<a) :
    ∃ M : FormModel Omega, M.μ=K.coins.μ ∧ Ultracontractive M ∧ ModelConservative M ∧ SharpNash a (modelNash M) ∧
      Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat M t))/(prodAlpha a*(2*a*t)^(-(a-1)⁻¹)))
        (𝓝[>]0) (𝓝 1) := by
  obtain ⟨M,hμ,hU,hC,hN,h⟩ := exact_product_endpoint K a ha
  refine ⟨M,hμ,hU,hC,hN,?_⟩
  have hp : 0<prodAlpha a*(2*a)^(-(a-1)⁻¹) :=
    mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
  have hh := h.div_const (prodAlpha a*(2*a)^(-(a-1)⁻¹))
  rw [div_self hp.ne'] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
  change 0<t at ht
  rw [Real.mul_rpow (show 0≤2*a by linarith) ht.le]
  ring

theorem H0_source_lower (K : GeneralConstructionFacts) :
    ∃ c>0, ∃ d>0, ∀ᶠ t : ℝ in 𝓝[>]0, c*Real.exp (d/t)≤H0 t := by
  refine ⟨Real.exp (-3)/2,by positivity,1,by norm_num,?_⟩
  filter_upwards [(tendsto_order.mp (full_literal_H0 K)).1 (1/2) (by norm_num)] with t ht
  have h := (lt_div_iff₀ (Real.exp_pos (1/t-3))).1 ht
  rw [sub_eq_add_neg,Real.exp_add] at h
  nlinarith only [h]

theorem slow_all_times_below_one (K : GeneralConstructionFacts) (a : ℝ) (ha : 0<a) (ha' : a<1) :
    ∃ M : FormModel Omega, ModelConservative M ∧ SharpNash a (modelNash M) ∧
      ∀ t>0, ¬BddAbove (modelHeatSet M t) := by
  obtain ⟨M,hC,hN,h⟩ := full_slow_product K a ha ha'.le
  exact ⟨M,hC,hN,fun t ht => h t ht (Or.inl ha')⟩

theorem slow_borderline (K : GeneralConstructionFacts) :
    ∃ M : FormModel Omega, ModelConservative M ∧ SharpNash 1 (modelNash M) ∧
      ∀ t>0, t≤1/2 → ¬BddAbove (modelHeatSet M t) := by
  obtain ⟨M,hC,hN,h⟩ := full_slow_product K 1 (by norm_num) le_rfl
  exact ⟨M,hC,hN,fun t ht ht' => h t ht (Or.inr ⟨rfl,ht'⟩)⟩
end BM

