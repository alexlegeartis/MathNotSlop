import Height
import PowerBound
import Sparse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Classical
namespace AV

theorem core_int (j : ℕ) {β : ℝ} (hβ : 0<β) (h1 : β<1) :
    IntegrableOn (fun t => Real.exp (β*hj j t)) (J j) volume ∧
    (∫ t in J j, Real.exp (β*hj j t)) ≤ 2*δ j/(1-β) := by
  let f := fun t => Real.exp (β*hj j t)
  let K := Icc (θ j-δ j) (θ j+δ j)
  have hc : Continuous f := Real.continuous_exp.comp (continuous_const.mul (hj_cont j))
  have hi : IntegrableOn f K volume := hc.integrableOn_Icc
  have hp := δ_pos j
  have hsub : K ⊆ Icc (θ j-2*(δ j/2)) (θ j+2*(δ j/2)) := by
    intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hg,hg'⟩ := power_bound (by linarith [δ_pos j] : 0<δ j/2) h1 hsub
  have hmajor : ∀ᵐ t ∂(volume : Measure ℝ), t∈K → f t≤(δ j)^β*|t-θ j|^(-β) := by
    filter_upwards [volume.ae_ne (θ j)] with t hne ht
    have hpos : 0 < |t-θ j| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hle : |t-θ j|≤δ j := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hb : base (δ j) (ε j) (t-θ j) ≤ δ j/|t-θ j| := by
      unfold base
      apply max_le
      · exact (le_div_iff₀ hpos).mpr (by linarith)
      · exact div_le_div_of_nonneg_left hp.le hpos (by linarith [ε_pos j])
    change Real.exp (β*Real.log (base (δ j) (ε j) (t-θ j)))≤_
    rw [mul_comm β,← Real.rpow_def_of_pos (base_pos _ _ _)]
    -- the inverse power identity is used below in the forward direction
    calc base (δ j) (ε j) (t-θ j)^β ≤ (δ j/|t-θ j|)^β :=
        Real.rpow_le_rpow (base_pos _ _ _).le hb hβ.le
      _ = _ := by rw [Real.div_rpow hp.le hpos.le,Real.rpow_neg hpos.le]; ring
  have hb := setIntegral_mono_on_ae hi (hg.const_mul ((δ j)^β)) measurableSet_Icc hmajor
  rw [integral_const_mul] at hb
  have hh : (∫ t in K,f t)≤2*δ j/(1-β) := by
    refine hb.trans ((mul_le_mul_of_nonneg_left hg' (Real.rpow_nonneg hp.le _)).trans ?_)
    rw [show 2*(δ j/2)=δ j by ring]
    calc (δ j)^β*(2*(δ j)^(1-β)/(1-β)) = 2*((δ j)^β*(δ j)^(1-β))/(1-β) := by ring
      _ = _ := by rw [← Real.rpow_add hp,show β+(1-β)=1 by ring,Real.rpow_one]
      _ ≤ _ := le_rfl
  have hJ : J j⊆K := Ioo_subset_Icc_self
  exact ⟨hi.mono_set hJ,(setIntegral_mono_set hi (Eventually.of_forall (fun t=> (Real.exp_pos _).le))
    (Eventually.of_forall hJ)).trans hh⟩

def bump (β : ℝ) (j : ℕ) (t : ℝ) : ℝ := (J j).indicator (fun t => Real.exp (β*hj j t)) t

theorem bump_nonneg (β : ℝ) (j : ℕ) (t : ℝ) : 0≤bump β j t := by
  unfold bump; by_cases h:t∈J j <;> simp [h,(Real.exp_pos _).le]

theorem bump_meas (β : ℝ) (j : ℕ) : Measurable (bump β j) :=
  (Real.continuous_exp.comp (continuous_const.mul (hj_cont j))).measurable.indicator measurableSet_Ioo

theorem bump_int {β : ℝ} (hβ : 0<β) (h1 : β<1) (j : ℕ) :
    Integrable (bump β j) volume := by
  unfold bump
  exact (integrable_indicator_iff measurableSet_Ioo).mpr (core_int j hβ h1).1

theorem bump_support (β : ℝ) (j : ℕ) {t : ℝ} (ht : t∉J j) :
    bump β j t=0 := by simp [bump,ht]

theorem exp_model_le (β t : ℝ) : Real.exp (β*H t) ≤ 1+∑' j, bump β j t := by
  by_cases h : ∃ j,t∈J j
  · obtain ⟨j,hj'⟩ := h
    rw [H_at (J_subset_E j hj'),tsum_eq_single j]
    · simp [bump,hj']
    · intro i hi
      apply bump_support
      intro hji
      exact hi (unique_E (J_subset_E i hji) (J_subset_E j hj'))
  · have hh : H t=0 := by
      unfold H; simp [show ∀ j,hj j t=0 from fun j => hj_zero_off (fun ht=>h ⟨j,ht⟩)]
    rw [hh,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_right (tsum_nonneg (fun j=> bump_nonneg β j t))

theorem global_exp {a b β : ℝ} (hab : a<b) (hβ : 0<β) (h1 : β<1)
    (out : ∀ j, ¬ Icc a b ⊆ E j) :
    IntegrableOn (fun t => Real.exp (β*H t)) (Icc a b) volume ∧
      (∫ t in Icc a b, Real.exp (β*H t)) ≤ (1+7/(1-β))*(b-a) := by
  let I := Icc a b
  let μ := volume.restrict I
  let q := fun j : ℕ => ∫ t,bump β j t ∂μ
  have hqi (j : ℕ) : Integrable (bump β j) μ := (bump_int hβ h1 j).restrict
  have hq (j : ℕ) : 0≤q j := integral_nonneg (bump_nonneg β j)
  have hqle (j : ℕ) : q j≤2*δ j/(1-β) := by
    have hh := integral_mono_measure (Measure.restrict_le_self (μ:=volume) (s:=I))
      (Eventually.of_forall (bump_nonneg β j)) (bump_int hβ h1 j)
    unfold q μ
    refine hh.trans ?_
    change (∫ t,(J j).indicator (fun t=>Real.exp (β*hj j t)) t) ≤ _
    rw [integral_indicator (show MeasurableSet (J j) from measurableSet_Ioo)]
    exact (core_int j hβ h1).2
  have hs : Summable q := ((summable_delta.mul_left 2).div_const (1-β)).of_nonneg_of_le hq hqle
  have hzero (j : ℕ) (hn : ¬(I∩J j).Nonempty) : q j=0 := by
    unfold q
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
    exact bump_support β j (fun hj=>hn ⟨t,ht,hj⟩)
  have hsum (F : Finset ℕ) : ∑ j∈F,q j≤7/(1-β)*(b-a) := by
    let G := F.filter fun j => (I∩J j).Nonempty
    have hG : ∑ j∈G,q j=∑ j∈F,q j := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hj'
      exact hzero j (by simpa [G,hj] using hj')
    have hsp := sparse_total hab.le G (fun j _=>out j) (fun j hj=>(Finset.mem_filter.mp hj).2)
    rw [← hG]
    calc
      ∑ j∈G,q j ≤ ∑ j∈G,(2*D j)/(1-β) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hqle j).trans (div_le_div_of_nonneg_right (by linarith [δ_small j,D_pos j]) (by linarith))
      _ = (∑ j∈G,2*D j)/(1-β) := by rw [Finset.sum_div]
      _ ≤ _ := by
        rw [show 7/(1-β)*(b-a)=7*(b-a)/(1-β) by ring]
        exact div_le_div_of_nonneg_right hsp (by linarith)
  have htsum : ∑' j,q j≤7/(1-β)*(b-a) := Real.tsum_le_of_sum_le hq hsum
  let f := fun t => Real.exp (β*H t)
  have hfm : Measurable f := Real.continuous_exp.measurable.comp (measurable_const.mul H_meas)
  have hm (j : ℕ) : Measurable (fun t=>ENNReal.ofReal (bump β j t)) :=
    (bump_meas β j).ennreal_ofReal
  have hmajor : ∀ t, ENNReal.ofReal (f t)≤1+∑' j,ENNReal.ofReal (bump β j t) := by
    intro t
    by_cases h : ∃ j,t∈J j
    · obtain ⟨j,hj'⟩ := h
      have hh := ENNReal.le_tsum (f:=fun i=>ENNReal.ofReal (bump β i t)) j
      rw [bump,indicator_of_mem hj'] at hh
      unfold f; rw [H_at (J_subset_E j hj')]
      exact hh.trans (le_add_self)
    · have hh : H t=0 := by
        unfold H; simp [show ∀ j,hj j t=0 from fun j => hj_zero_off (fun ht=>h ⟨j,ht⟩)]
      simp [f,hh]
  have hg : (∫⁻ t, ENNReal.ofReal (f t) ∂μ)≤ ENNReal.ofReal ((1+7/(1-β))*(b-a)) := by
    refine (lintegral_mono hmajor).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_one,lintegral_tsum (fun j=>(hm j).aemeasurable)]
    have hμ : μ univ = ENNReal.ofReal (b-a) := by simp [μ,I,Real.volume_Icc]
    rw [hμ]
    have eq (j : ℕ) : (∫⁻ t, ENNReal.ofReal (bump β j t) ∂μ)=ENNReal.ofReal (q j) :=
      (ofReal_integral_eq_lintegral_ofReal (hqi j) (Eventually.of_forall (bump_nonneg β j))).symm
    simp only [eq,← ENNReal.ofReal_tsum_of_nonneg hq hs]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hab.le) (tsum_nonneg hq)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hf : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable (Eventually.of_forall (fun t=>(Real.exp_pos _).le))).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg)
  refine ⟨hf,?_⟩
  change (∫ t,f t ∂μ)≤_
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall (fun t=>(Real.exp_pos _).le))] at hg
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hg

end AV
