import MarkovMoments
import FullEnv
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

def signedRow (c : ℝ) (w : SignSeq) (i : ℤ) : ℝ≥0 := Real.toNNReal (1+c*sign (w i))

theorem signedRow_val {c : ℝ} (hc : 0<c) (h1 : c<1) (w : SignSeq) (i : ℤ) :
    (signedRow c w i:ℝ)=1+c*sign (w i) := by
  unfold signedRow
  apply Real.coe_toNNReal
  cases h : w i <;> simp [sign,h] <;> linarith

theorem signedRow_bounds {c : ℝ} (hc : 0<c) (h1 : c<1) (w : SignSeq) (i : ℤ) :
    0<(signedRow c w i:ℝ) ∧ (signedRow c w i:ℝ)≤1+c := by
  rw [signedRow_val hc h1]
  constructor <;> cases h : w i <;> simp [sign,h] <;> linarith

def markovField (n : ℕ) (c : ℝ) (w : SignSeq) : Env (n+1) :=
  firstOnly n (signedRow c w)

def markovMeasure (n : ℕ) (c : ℝ) (μ : Measure SignSeq) : Measure (Env (n+1)) :=
  μ.map (markovField n c)

theorem signedRow_measurable (c : ℝ) (i : ℤ) :
    Measurable (fun w : SignSeq => signedRow c w i) :=
  (show Measurable (fun b : Bool => Real.toNNReal (1+c*sign b)) from Measurable.of_discrete).comp (measurable_pi_apply i)

theorem markovField_measurable (n : ℕ) (c : ℝ) : Measurable (markovField n c) := by
  apply measurable_pi_lambda
  intro s
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) s
  · exact signedRow_measurable c i
  · exact measurable_const

theorem markov_probability {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ)
    (n : ℕ) (c : ℝ) : IsProbabilityMeasure (markovMeasure n c μ) := by
  letI : IsProbabilityMeasure μ := h.probability
  exact Measure.isProbabilityMeasure_map (markovField_measurable n c).aemeasurable

theorem markov_shift (n : ℕ) (c : ℝ) (h : Increments (n+1)) :
    envShift h ∘ markovField n c = markovField n c ∘ signShift (h 0) := by
  funext w s i
  refine Fin.cases ?_ (fun j => ?_) s
  · simp [Function.comp,envShift,markovField,firstOnly,signedRow,signShift]
  · simp [Function.comp,envShift,markovField,firstOnly]

theorem markov_field_positive_bounded (n : ℕ) {c : ℝ} (hc : 0<c) (h1 : c<1) :
    ∀ w s i, 0<(markovField n c w s i:ℝ) ∧ (markovField n c w s i:ℝ)≤1+c := by
  intro w s i
  refine Fin.cases ?_ (fun j=> ?_) s
  · exact signedRow_bounds hc h1 w i
  · change 0<(1:ℝ) ∧ 1≤1+c; constructor <;> linarith

theorem markov_admissible {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ)
    (n : ℕ) {c : ℝ} (hc : 0<c) (h1 : c<1) : Admissible (markovMeasure n c μ) := by
  letI : IsProbabilityMeasure μ := h.probability
  constructor
  · intro a
    unfold markovMeasure
    rw [Measure.map_map (shift_measurable a) (markovField_measurable n c),markov_shift,
      ← Measure.map_map (markovField_measurable n c) (signShift_measurable (a 0)),h.stationary]
  · unfold markovMeasure
    rw [lintegral_map (zeroEnergy_measurable (n+1)) (markovField_measurable n c)]
    have H : (∫⁻ w, ∏ s : Fin (n+1), (markovField n c w s 0:ℝ≥0∞) ∂μ) ≤
        ∫⁻ _ : SignSeq, ENNReal.ofReal (1+c) ∂μ := by
      apply lintegral_mono
      intro w
      simp only [markovField,firstOnly,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,ENNReal.coe_one,prod_const_one,mul_one]
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (signedRow_bounds hc h1 w 0).2
    exact H.trans_lt (by simp)

theorem markov_row_mix {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ)
    (m : MarkovMixPrior) (hd : 0<δ) (h1 : δ<1) (n : ℕ) (c : ℝ) :
    GeomMix (markovMeasure n c μ) (fun W i => W 0 i) := by
  have H := mix_transform (m δ hd h1 μ h) (fun b => Real.toNNReal (1+c*sign b)) Measurable.of_discrete
  obtain ⟨C,α,hC,hα,hα1,hg⟩ := H
  refine ⟨C,α,hC,hα,hα1,?_⟩
  intro k hk U V hU hV
  let F : Env (n+1) → ({i : ℤ // i ≤ 0 }→ℝ≥0) := fun W i=> W 0 i.val
  let G : Env (n+1) → ({i : ℤ // (k:ℤ) ≤ i }→ℝ≥0) := fun W i=> W 0 i.val
  have hmF : Measurable F := measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp (measurable_pi_apply (0:Fin (n+1))))
  have hmG : Measurable G := measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp (measurable_pi_apply (0:Fin (n+1))))
  have hU' : MeasurableSet (F⁻¹' U) := hmF hU
  have hV' : MeasurableSet (G⁻¹' V) := hmG hV
  change |(markovMeasure n c μ).real ((F⁻¹' U)∩(G⁻¹' V))-
    (markovMeasure n c μ).real (F⁻¹' U)*(markovMeasure n c μ).real (G⁻¹' V)|≤C*α^k
  simp only [markovMeasure,measureReal_def,Measure.map_apply (markovField_measurable n c) (hU'.inter hV'),
    Measure.map_apply (markovField_measurable n c) hU',Measure.map_apply (markovField_measurable n c) hV']
  exact hg k hk U V hU hV

theorem three_first_real (n : ℕ) (a b : ℝ) (ha hb h) (v : ℤ→ℝ≥0) :
    (partition (threeLaw a b ha hb h) (firstOnly n v)).toReal =
      a*(v (-1):ℝ)+b*(v 0:ℝ)+a*(v 1:ℝ) := by
  rw [partition_firstOnly,tsum_eq_sum (s:={-1,0,1})]
  · simp_rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul ((threeLaw a b ha hb h).nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (f:=fun i => (threeLaw a b ha hb h) i*(v i:ℝ))
      (fun i _ => mul_nonneg ((threeLaw a b ha hb h).nonneg i) (NNReal.coe_nonneg _)),
      ENNReal.toReal_ofReal (sum_nonneg (fun i _ => mul_nonneg ((threeLaw a b ha hb h).nonneg i) (NNReal.coe_nonneg _)))]
    norm_num [threeLaw,atomMass]
    ring
  · intro i hi
    have H : i≠(-1) ∧ i≠0 ∧ i≠1 := by simpa using hi
    simp [threeLaw,atomMass,H.1,H.2.1,H.2.2]

theorem markov_partition_real (n : ℕ) (a b : ℝ) (ha hb h) {c : ℝ} (hc : 0<c) (h1 : c<1) (w : SignSeq) :
    (partition (threeLaw a b ha hb h) (markovField n c w)).toReal =
      1+c*threeSignal a b (tripleEval w) := by
  rw [markovField,three_first_real]
  simp_rw [signedRow_val hc h1]
  unfold threeSignal tripleEval
  have hb' : b=1-2*a := by linarith
  rw [hb']
  ring

def partMean {n : ℕ} (p : Law ℤ) (μ : Measure (Env n)) : ℝ :=
  ∫ W, (partition p W).toReal ∂μ
def partSecond {n : ℕ} (p : Law ℤ) (μ : Measure (Env n)) : ℝ :=
  ∫ W, (partition p W).toReal^2 ∂μ

theorem markov_environment_mean {δ : ℝ} {μ : Measure SignSeq} (hM : MarkovSpec δ μ)
    (n : ℕ) (a b : ℝ) (ha hb h) {c : ℝ} (hc : 0<c) (h1 : c<1) :
    partMean (threeLaw a b ha hb h) (markovMeasure n c μ)=1 := by
  unfold partMean markovMeasure
  rw [integral_map (markovField_measurable n c).aemeasurable
    (f:=fun W => (partition (threeLaw a b ha hb h) W).toReal)
    (partition_measurable _).ennreal_toReal.aestronglyMeasurable]
  simp_rw [markov_partition_real n a b ha hb h hc h1]
  exact markov_linear_mean hM a b c

theorem markov_environment_second {δ : ℝ} {μ : Measure SignSeq} (hM : MarkovSpec δ μ)
    (n : ℕ) (a b : ℝ) (ha hb h) {c : ℝ} (hc : 0<c) (h1 : c<1) :
    partSecond (threeLaw a b ha hb h) (markovMeasure n c μ)=
      1+c^2*(2*a^2+b^2+4*a*b*(2*δ-1)+2*a^2*(2*δ-1)^2) := by
  unfold partSecond markovMeasure
  rw [integral_map (markovField_measurable n c).aemeasurable
    (f:=fun W => (partition (threeLaw a b ha hb h) W).toReal^2)
    ((partition_measurable _).ennreal_toReal.pow_const _).aestronglyMeasurable]
  simp_rw [markov_partition_real n a b ha hb h hc h1]
  exact markov_quadratic_mean hM a b c

/-- All the stated Markov strengthening: a genuine strictly positive bounded
    admissible spatially geometrically mixing environment whose second
    moments violate the conjectured concave order. -/
theorem pinned_markov_counterexample (hEx : MarkovExistPrior) (hMix : MarkovMixPrior)
    (n : ℕ) {δ c : ℝ} (hd : 0<δ) (hδ : δ<2/11) (hc : 0<c) (h1 : c<1) :
    ∃ μ : Measure SignSeq, MarkovSpec δ μ ∧
      IsProbabilityMeasure (markovMeasure n c μ) ∧ Admissible (markovMeasure n c μ) ∧
      GeomMix (markovMeasure n c μ) (fun W i => W 0 i) ∧
      (∀ w s i, 0<(markovField n c w s i:ℝ) ∧ (markovField n c w s i:ℝ)≤1+c) ∧
      partMean p0 (markovMeasure n c μ)=1 ∧ partMean q0 (markovMeasure n c μ)=1 ∧
      partSecond p0 (markovMeasure n c μ)=1+c^2*(17/50+(12/25)*(2*δ-1)+(9/50)*(2*δ-1)^2) ∧
      partSecond q0 (markovMeasure n c μ)=1+c^2*(3/8+(1/2)*(2*δ-1)+(1/8)*(2*δ-1)^2) ∧
      partSecond q0 (markovMeasure n c μ)<partSecond p0 (markovMeasure n c μ) := by
  obtain ⟨μ,hM⟩ := hEx δ hd (by linarith)
  refine ⟨μ,hM,markov_probability hM n c,markov_admissible hM n hc h1,
    markov_row_mix hM hMix hd (by linarith) n c,markov_field_positive_bounded n hc h1,
    markov_environment_mean hM n _ _ _ _ _ hc h1,markov_environment_mean hM n _ _ _ _ _ hc h1,?_,?_,?_⟩
  · rw [p0,markov_environment_second hM n _ _ _ _ _ hc h1]
    ring
  · rw [q0,markov_environment_second hM n _ _ _ _ _ hc h1]
    ring
  · rw [p0,q0,markov_environment_second hM n _ _ _ _ _ hc h1,markov_environment_second hM n _ _ _ _ _ hc h1]
    have H := variance_gap (2*δ-1)
    have H' := markov_gap_positive hδ hc
    nlinarith [mul_le_mul_of_nonneg_left H.le (sq_nonneg c),mul_le_mul_of_nonneg_left H.ge (sq_nonneg c)]

end
end Junk

