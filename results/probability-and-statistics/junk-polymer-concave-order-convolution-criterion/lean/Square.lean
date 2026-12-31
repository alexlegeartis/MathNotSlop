import OrderBridge
open scoped ENNReal NNReal Topology
open Filter Set Function MeasureTheory
namespace Junk
noncomputable section

def squareDeficit (z : ℝ≥0) : ℝ≥0∞ := (z^2:ℝ≥0)

theorem squareDeficit_convex : ExtendedConvex squareDeficit := by
  constructor
  · exact measurable_coe_nnreal_ennreal.comp (measurable_id.pow_const _)
  · intro x y θ hθ
    simp only [squareDeficit,← ENNReal.coe_mul,← ENNReal.coe_add,ENNReal.coe_le_coe]
    have H : ((θ:ℝ)*x^2+(1-(θ:ℝ))*y^2) - ((θ:ℝ)*x+(1-(θ:ℝ))*y)^2 =
        (θ:ℝ)*(1-(θ:ℝ))*((x:ℝ)-y)^2 := by ring
    have H0 : 0≤(θ:ℝ)*(1-(θ:ℝ))*((x:ℝ)-y)^2 :=
      mul_nonneg (mul_nonneg θ.property (sub_nonneg.mpr (by exact_mod_cast hθ))) (sq_nonneg _)
    have H' : ((θ:ℝ)*x+(1-(θ:ℝ))*y)^2 ≤ (θ:ℝ)*x^2+(1-(θ:ℝ))*y^2 := by linarith
    apply NNReal.coe_le_coe.mp
    push_cast [NNReal.coe_sub hθ]
    exact H'

def negativeSquare : ConcaveTest := ⟨0,0,squareDeficit,squareDeficit_convex⟩

theorem negativeSquare_expectation {n : ℕ} (p : Law ℤ) (μ : Measure (Env n))
    (h : 0<partSecond p μ) :
    expectedConcave μ (partition p) negativeSquare=-(ENNReal.ofReal (partSecond p μ):EReal) := by
  have hi : Integrable (fun W : Env n => (partition p W).toReal^2) μ := by
    by_contra hn
    have H := integral_undef hn
    change partSecond p μ=0 at H
    exact h.ne' H
  have H := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun W => sq_nonneg ((partition p W).toReal)))
  change ENNReal.ofReal (partSecond p μ)=∫⁻ W,ENNReal.ofReal ((partition p W).toReal^2) ∂μ at H
  simp only [expectedConcave,negativeSquare,zero_mul,zero_add,EReal.coe_zero,zero_sub,squareDeficit]
  rw [H]
  congr 1
  apply EReal.coe_ennreal_eq_coe_ennreal_iff.mpr
  apply lintegral_congr
  intro W
  calc
    _ = ENNReal.ofReal (((partition p W).toNNReal^2:ℝ≥0):ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ = _ := by rw [NNReal.coe_pow,ENNReal.coe_toNNReal_eq_toReal]

/-- Exact negative-square source-test refutation if the q second moment is
    positive and strictly smaller than p's. No call-characterization premise. -/
theorem negative_square_violation {n : ℕ} (p q : Law ℤ) (μ : Measure (Env n))
    (hq : 0<partSecond q μ) (hgap : partSecond q μ<partSecond p μ) :
    ¬SourceConcaveCompare μ (partition q) (partition p) := by
  intro h
  have H := h negativeSquare
  rw [negativeSquare_expectation q μ hq,negativeSquare_expectation p μ (hq.trans hgap)] at H
  have H' := EReal.coe_ennreal_le_coe_ennreal_iff.mp (EReal.neg_le_neg_iff.mp H)
  exact (ENNReal.ofReal_le_ofReal_iff hq.le).mp H' |>.not_gt hgap

theorem pinned_periodic_concave_failure (n : ℕ) {c : ℝ} (hc : 0<c) (h1 : c<1) :
    ¬SourceConcaveCompare (periodicMeasure n (altRow c)) (partition q0) (partition p0) := by
  obtain ⟨_,_,_,hq,hgap⟩ := pinned_periodic_moments n hc h1
  exact negative_square_violation p0 q0 _ (by rw [hq]; norm_num) hgap

theorem pinned_markov_concave_failure (hEx : MarkovExistPrior) (hMix : MarkovMixPrior)
    (n : ℕ) {δ c : ℝ} (hd : 0<δ) (hδ : δ<2/11) (hc : 0<c) (h1 : c<1) :
    ∃ μ : Measure SignSeq, MarkovSpec δ μ ∧
      IsProbabilityMeasure (markovMeasure n c μ) ∧ Admissible (markovMeasure n c μ) ∧
      GeomMix (markovMeasure n c μ) (fun W i => W 0 i) ∧
      (∀ w s i, 0<(markovField n c w s i:ℝ) ∧ (markovField n c w s i:ℝ)≤1+c) ∧
      ¬SourceConcaveCompare (markovMeasure n c μ) (partition q0) (partition p0) := by
  obtain ⟨μ,hM,hprob,hAd,hmix,hbound,_,_,_,hq,hgap⟩ :=
    pinned_markov_counterexample hEx hMix n hd hδ hc h1
  refine ⟨μ,hM,hprob,hAd,hmix,hbound,negative_square_violation p0 q0 _ ?_ hgap⟩
  rw [hq]
  have H : 3/8+(1/2:ℝ)*(2*δ-1)+(1/8)*(2*δ-1)^2=δ/2+δ^2/2 := by ring
  rw [H]
  positivity

end
end Junk

