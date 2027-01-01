import Mixture
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def MaxScale {n : ℕ} (f : ℝ→ℝ) (x : Fin (n+1)→ℝ) (θ : ℝ) : Prop :=
  0<θ ∧ ∀ q>0, scaleLik f x q≤scaleLik f x θ
theorem scale_power_converse {k : ℕ} (σ : Fin k→ℝ) (hσ : ∀ i, |σ i|=1)
    (f g : ℝ→ℝ) (hf : ∀ i z, 0<f (σ i*Real.exp z))
    (C : Fin k→ℝ) (hC : ∀ i, 0<C i) (c : ℝ) (hc : 0<c)
    (hpow : ∀ i z, g (σ i*Real.exp z)=C i*|σ i*Real.exp z|^(c-1)*(f (σ i*Real.exp z))^c) :
    ∀ n : ℕ, ∀ x : Fin (n+1)→ℝ, Supported σ x →
      ∀ θ, MaxScale f x θ ↔ MaxScale g x θ := by
  intro n x hs θ
  choose i z hdata using hs
  have H (q : ℝ) (hq : 0<q) :
      scaleLik g x q=(∑ j, (Real.log (C (i j))+(c-1)*z j))+c*scaleLik f x q := by
    have H1 (j : Fin (n+1)) :
        Real.log (q*g (q*x j)) = Real.log (C (i j))+(c-1)*z j+c*Real.log (q*f (q*x j)) := by
      have ex : q*x j=σ (i j)*Real.exp (z j+Real.log q) := by
        rw [hdata j,Real.exp_add,Real.exp_log hq]; ring
      rw [ex,hpow]
      have hF := hf (i j) (z j+Real.log q)
      have hab : |σ (i j)*Real.exp (z j+Real.log q)|=Real.exp (z j+Real.log q) := by rw [abs_mul,hσ,abs_of_pos (Real.exp_pos _),one_mul]
      rw [hab]
      have hT : 0<C (i j)*(Real.exp (z j+Real.log q))^(c-1) := mul_pos (hC _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      have hT' : 0<C (i j)*(Real.exp (z j+Real.log q))^(c-1)*(f (σ (i j)*Real.exp (z j+Real.log q)))^c :=
        mul_pos hT (Real.rpow_pos_of_pos hF _)
      rw [Real.log_mul hq.ne' hT'.ne',Real.log_mul hT.ne' (Real.rpow_pos_of_pos hF _).ne',
        Real.log_mul (hC _).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
        Real.log_rpow (Real.exp_pos _),Real.log_rpow hF,Real.log_exp,Real.log_mul hq.ne' hF.ne']
      ring
    unfold scaleLik
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj; exact H1 j
  constructor <;> intro hm <;> refine ⟨hm.1,?_⟩ <;> intro q hq
  · rw [H q hq,H θ hm.1]
    gcongr; exact hm.2 q hq
  · have H' := hm.2 q hq
    rw [H q hq,H θ hm.1] at H'
    exact le_of_mul_le_mul_left (by linarith) hc
def extendedMixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω→ℝ→ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (F a x) ∂μ
def scaleKernel (f : ℝ→ℝ) (s x : ℝ) : ℝ := (1/s)*f (x/s)
lemma scaleKernel_sign_identity {k : ℕ} (σ : Fin k→ℝ) (f : ℝ→ℝ) (i : Fin k) (s z : ℝ) (hs : 0<s) :
    Real.exp z*scaleKernel f s (σ i*Real.exp z)=SignDensity σ f i (z-Real.log s) := by
  unfold scaleKernel SignDensity
  rw [Real.exp_sub,Real.exp_log hs]
  have e : σ i*Real.exp z/s=σ i*(Real.exp z/s) := by ring
  rw [e]; ring
theorem scale_mixture_log_regular {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (σ : Fin k→ℝ) (f : ℝ→ℝ) (hf : Measurable f)
    (hpos : ∀ i z, 0<SignDensity σ f i z)
    (hcont : ∀ i, Continuous (SignDensity σ f i)) (hv : ∀ i, Vanishes (SignDensity σ f i))
    (s : Ω→ℝ) (hs : Measurable s) (hsp : ∀ a, 0<s a) :
    ∀ i : Fin k,
      let m := mixture μ (fun a x => scaleKernel f (s a) x)
      (∀ z, 0<SignDensity σ m i z) ∧ Continuous (SignDensity σ m i) ∧ Vanishes (SignDensity σ m i) ∧
      ∀ z, extendedMixture μ (fun a x => scaleKernel f (s a) x) (σ i*Real.exp z) =
        ENNReal.ofReal (m (σ i*Real.exp z)) := by
  intro i
  dsimp only
  let H := SignDensity σ f i
  obtain ⟨M,hM,hbound⟩ := vanishes_bdd (hcont i) (hv i)
  let F : Ω→ℝ→ℝ := fun a z => H (z-Real.log (s a))
  have hFa : Measurable (Function.uncurry F) :=
    (hcont i).measurable.comp (measurable_snd.sub (Real.measurable_log.comp (hs.comp measurable_fst)))
  have hc : ∀ a, Continuous (F a) := fun a=>(hcont i).comp (continuous_id.sub continuous_const)
  have hv' (a : Ω) : Vanishes (F a) := by
    simpa [F,H] using vanishes_shift_scale (hv i) (Real.log (s a)) 1 1 zero_lt_one zero_lt_one
  have hregular := mixture_regular μ F (fun _=>M) hFa (integrable_const _) (fun a z=>hbound _) (fun a z=>hpos _ _) hc hv'
  have eq_log : SignDensity σ (mixture μ (fun a x=>scaleKernel f (s a) x)) i = mixture μ F := by
    funext z
    unfold SignDensity mixture
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun a=>scaleKernel_sign_identity σ f i (s a) z (hsp a))
  rw [eq_log]
  refine ⟨hregular.1,hregular.2.1,hregular.2.2,?_⟩
  intro z
  have hk (a : Ω) : scaleKernel f (s a) (σ i*Real.exp z) = F a z / Real.exp z := by
    have h := scaleKernel_sign_identity σ f i (s a) z (hsp a)
    apply (eq_div_iff (Real.exp_pos _).ne').2
    simpa [mul_comm,F,H] using h
  have hi : Integrable (fun a=>scaleKernel f (s a) (σ i*Real.exp z)) μ := by
    have h : (fun a=>scaleKernel f (s a) (σ i*Real.exp z)) = fun a=>F a z/Real.exp z := funext hk
    rw [h]
    have hInt : Integrable (fun a=>F a z) μ :=
      (integrable_const M).mono' (hFa.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun a=>by simpa [Real.norm_eq_abs] using hbound (z-Real.log (s a))))
    exact hInt.div_const _
  have hn : ∀ a, 0≤scaleKernel f (s a) (σ i*Real.exp z) := by
    intro a; rw [hk]; exact div_nonneg (hpos i _).le (Real.exp_pos _).le
  exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)).symm

#print axioms scale_power_converse
#print axioms scale_mixture_log_regular
end
end DLS
