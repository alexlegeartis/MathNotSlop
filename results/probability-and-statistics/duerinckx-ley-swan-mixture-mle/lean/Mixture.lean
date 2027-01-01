import Density
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω→ℝ→ℝ) (x : ℝ) : ℝ :=
  ∫ a, F a x ∂μ
lemma vanishes_bdd {f : ℝ→ℝ} (hc : Continuous f) (hv : Vanishes f) :
    ∃ M : ℝ, 0<M ∧ ∀ x, |f x|≤M := by
  obtain ⟨R,hR,ht⟩ := hv 1 zero_lt_one
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (-R) R).Nonempty from ⟨0,by constructor <;> linarith⟩) hc.abs.continuousOn
  refine ⟨max 1 (|f r|),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x
  by_cases hx : |x|≤R
  · exact (show |f x|≤|f r| from hmax (abs_le.mp hx)).trans (le_max_right _ _)
  · exact (ht x (le_of_not_ge hx)).trans (le_max_left _ _)
lemma vanishes_shift_scale {f : ℝ→ℝ} (hv : Vanishes f) (m σ c : ℝ) (hσ : 0<σ) (hc : 0<c) :
    Vanishes (fun x => c*f ((x-m)/σ)) := by
  intro ε he
  obtain ⟨R,hR,ht⟩ := hv (ε/c) (by positivity)
  let S := σ*R+|m|
  refine ⟨S,by dsimp [S]; positivity,?_⟩
  intro x hx
  have H := abs_add_le (x-m) m
  rw [sub_add_cancel] at H
  have h' : R≤|(x-m)/σ| := by
    rw [abs_div,abs_of_pos hσ,le_div_iff₀ hσ]
    dsimp [S] at hx
    nlinarith
  have hh := ht _ h'
  rw [abs_mul,abs_of_pos hc]
  have e : c*(ε/c)=ε := by field_simp [hc.ne']
  linarith [mul_le_mul_of_nonneg_left hh hc.le]
lemma mixture_regular {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω→ℝ→ℝ) (E : Ω→ℝ) (hF : Measurable (Function.uncurry F))
    (hE : Integrable E μ) (hbound : ∀ a x, |F a x|≤E a)
    (hpos : ∀ a x, 0<F a x) (hcont : ∀ a, Continuous (F a)) (hvan : ∀ a, Vanishes (F a)) :
    (∀ x, 0<mixture μ F x) ∧ Continuous (mixture μ F) ∧ Vanishes (mixture μ F) := by
  have hmeas (x : ℝ) : AEStronglyMeasurable (fun a => F a x) μ :=
    (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hi (x : ℝ) : Integrable (fun a => F a x) μ :=
    hE.mono' (hmeas x) (Filter.Eventually.of_forall (fun a=>by simpa [Real.norm_eq_abs] using hbound a x))
  have hp (x : ℝ) : 0<mixture μ F x := by
    unfold mixture
    rw [integral_pos_iff_support_of_nonneg (fun a => (hpos a x).le) (hi x)]
    have H : Function.support (fun a=>F a x)=univ := by ext a; simp [Function.support,(hpos a x).ne']
    simp [H]
  have hc : Continuous (mixture μ F) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_integral_filter_of_dominated_convergence E
    · exact Filter.Eventually.of_forall hmeas
    · exact Filter.Eventually.of_forall (fun y=>Filter.Eventually.of_forall (fun a=>by simpa [Real.norm_eq_abs] using hbound a y))
    · exact hE
    · exact Filter.Eventually.of_forall (fun a => (hcont a).continuousAt)
  have hv : Vanishes (mixture μ F) := by
    unfold Vanishes
    by_contra! h
    obtain ⟨ε,he,hbad⟩ := h
    choose x hx hb using fun n : ℕ => hbad (n+1:ℝ) (by positivity)
    have hlim (a : Ω) : Tendsto (fun n => F a (x n)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hd
      obtain ⟨R,hR,hv⟩ := hvan a (δ/2) (by linarith : 0<δ/2)
      have ev : ∀ᶠ n : ℕ in atTop, R≤(n:ℝ) := (tendsto_atTop.1 tendsto_natCast_atTop_atTop) R
      filter_upwards [ev] with n hn
      rw [Real.dist_eq,sub_zero]
      exact (hv _ (by linarith [hx n])).trans_lt (by linarith)
    have H := tendsto_integral_of_dominated_convergence E (fun n=>hmeas (x n)) hE
      (fun n=>Filter.Eventually.of_forall (fun a=>by simpa [Real.norm_eq_abs] using hbound a (x n)))
      (Filter.Eventually.of_forall hlim)
    simp only [integral_zero] at H
    have H' := Metric.tendsto_nhds.mp H ε he
    have ⟨n,hn⟩ := H'.exists
    rw [Real.dist_eq,sub_zero] at hn
    exact (not_lt_of_ge (hb n).le) hn
  exact ⟨hp,hc,hv⟩
lemma mixture_probability_density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω→ℝ→ℝ) (hF : Measurable (Function.uncurry F)) (hD : ∀ a, Density (F a))
    (hE : ∃ E, Integrable E μ ∧ ∀ a x, |F a x|≤E a) :
    Density (mixture μ F) := by
  have hprod : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun a => (hD a).1),?_⟩
    have H : (fun a => ∫ y, ‖Function.uncurry F (a,y)‖) = fun _=>1 := by
      funext a
      simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_pos ((hD a).2.2 _)]
      exact (hD a).2.1
    rw [H]; exact integrable_const _
  refine ⟨hprod.integral_prod_right,?_ ,?_⟩
  · unfold mixture
    calc
      (∫ x, ∫ a, F a x ∂μ) = ∫ p, Function.uncurry F p ∂(μ.prod volume) := (integral_prod_symm _ hprod).symm
      _ = ∫ a, (∫ y : ℝ, F a y) ∂μ := integral_prod _ hprod
      _ = 1 := by
        have H : (fun a => ∫ y,F a y)=fun _=>1 := funext fun a=>(hD a).2.1
        rw [H]; simp
  · intro x
    obtain ⟨E,hEi,hb⟩ := hE
    have hi : Integrable (fun a => F a x) μ :=
      hEi.mono' (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun a=>by simpa [Real.norm_eq_abs] using hb a x))
    unfold mixture
    rw [integral_pos_iff_support_of_nonneg (fun a => ((hD a).2.2 x).le) hi]
    have H : Function.support (fun a=>F a x)=univ := by ext a; simp [Function.support,((hD a).2.2 x).ne']
    simp [H]
theorem regular_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω→ℝ→ℝ) (E : Ω→ℝ) (hm : Measurable (Function.uncurry F))
    (he : Integrable E μ) (hb : ∀ a x, |F a x|≤E a)
    (hd : ∀ a, Density (F a)) (hc : ∀ a, Continuous (F a)) (hv : ∀ a, Vanishes (F a)) :
    Density (mixture μ F) ∧ Continuous (mixture μ F) ∧ Vanishes (mixture μ F) := by
  have H := mixture_regular μ F E hm he hb (fun a=>(hd a).2.2) hc hv
  exact ⟨mixture_probability_density μ F hm hd ⟨E,he,hb⟩,H.2⟩
lemma location_scale_density (f : ℝ→ℝ) (hf : Density f) (m σ : ℝ) (hσ : 0<σ) :
    Density (fun x=>1/σ*f ((x-m)/σ)) := by
  have h1 := (hf.1.comp_mul_left' (inv_ne_zero hσ.ne')).comp_sub_right m
  have hi : Integrable (fun x=>1/σ*f ((x-m)/σ)) := by
    simpa [div_eq_mul_inv,mul_comm (σ⁻¹)] using h1.const_mul (1/σ)
  refine ⟨hi,?_ ,fun x => mul_pos (by positivity) (hf.2.2 _)⟩
  rw [integral_const_mul]
  have H : (∫ x, f ((x-m)/σ))=σ := by
    simp_rw [div_eq_inv_mul]
    rw [show (fun x=>f (σ⁻¹*(x-m)))=fun x=>(fun y=>f (σ⁻¹*y)) (x+ -m) by funext x; ring_nf]
    calc
      _ = ∫ y, f (σ⁻¹*y) := integral_add_right_eq_self (fun y : ℝ => f (σ⁻¹*y)) (-m)
      _ = σ := by rw [Measure.integral_comp_inv_mul_left,abs_of_pos hσ,smul_eq_mul,hf.2.1,mul_one]
  rw [H]; field_simp [hσ.ne']
theorem location_scale_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℝ→ℝ) (hf : Density f) (hc : Continuous f) (hv : Vanishes f)
    (m σ : Ω→ℝ) (hm : Measurable m) (hs : Measurable σ) (hσ : ∀ a, 0<σ a)
    (he : Integrable (fun a=>1/σ a) μ) :
    Density (mixture μ (fun a x=>1/σ a*f ((x-m a)/σ a))) ∧
    Continuous (mixture μ (fun a x=>1/σ a*f ((x-m a)/σ a))) ∧
    Vanishes (mixture μ (fun a x=>1/σ a*f ((x-m a)/σ a))) := by
  obtain ⟨M,hM,hbound⟩ := vanishes_bdd hc hv
  apply regular_mixture μ _ (fun a=>M*(1/σ a))
  · exact (measurable_const.div (hs.comp measurable_fst)).mul
      (hc.measurable.comp ((measurable_snd.sub (hm.comp measurable_fst)).div (hs.comp measurable_fst)))
  · exact he.const_mul M
  · intro a x
    rw [abs_mul,abs_of_nonneg (div_nonneg zero_le_one (hσ a).le : 0≤1/σ a),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound _) (div_nonneg zero_le_one (hσ a).le)
  · exact fun a => location_scale_density f hf (m a) (σ a) (hσ a)
  · intro a
    exact continuous_const.mul (hc.comp ((continuous_id.sub continuous_const).div_const _))
  · intro a
    exact vanishes_shift_scale hv (m a) (σ a) (1/σ a) (hσ a) (div_pos zero_lt_one (hσ a))
theorem location_translation_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℝ→ℝ) (hf : Density f) (hc : Continuous f) (hv : Vanishes f)
    (m : Ω→ℝ) (hm : Measurable m) :
    Density (mixture μ (fun a x=>f (x-m a))) ∧ Continuous (mixture μ (fun a x=>f (x-m a))) ∧
      Vanishes (mixture μ (fun a x=>f (x-m a))) := by
  simpa only [div_one,one_mul] using location_scale_mixture μ f hf hc hv m (fun _=>1) hm measurable_const
    (fun _=>zero_lt_one) (by simpa using (integrable_const (1:ℝ) (μ:=μ)))
#print axioms regular_mixture
#print axioms location_scale_mixture
#print axioms location_translation_mixture
end
end DLS
