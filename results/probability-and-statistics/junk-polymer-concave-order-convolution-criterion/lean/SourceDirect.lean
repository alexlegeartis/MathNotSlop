import Square
open scoped ENNReal NNReal Topology
open Filter Set Function MeasureTheory
namespace Junk
noncomputable section

theorem expectedConcave_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (g : Ω→Ω') (hg : Measurable g)
    (X : Ω'→ℝ≥0∞) (hX : Measurable X) (f : ConcaveTest) :
    expectedConcave (μ.map g) X f=expectedConcave μ (X∘g) f := by
  unfold expectedConcave
  have hm : Measurable (fun w : Ω' => f.deficit (X w).toNNReal) := f.convex.1.comp hX.ennreal_toNNReal
  rw [lintegral_map hX hg,lintegral_map hm hg]
  rfl

theorem full_source_test_extension (n : ℕ) (μ : Measure (Env n)) (p q : Law ℤ) :
    SourceConcaveCompare (μ.map (extendEnv n))
      (fun W => partition q (restrictEnv n W))
      (fun W => partition p (restrictEnv n W)) ↔
      SourceConcaveCompare μ (partition q) (partition p) := by
  have H (r : Law ℤ) (f : ConcaveTest) :
      expectedConcave (μ.map (extendEnv n)) (fun W => partition r (restrictEnv n W)) f =
        expectedConcave μ (partition r) f := by
    have hm : Measurable (fun W : FullEnv => partition r (restrictEnv n W)) := (partition_measurable r).comp (restrict_measurable n)
    rw [expectedConcave_map μ (extendEnv n) (extend_measurable n) _ hm f]
    simp [Function.comp_def,restrict_extend]
  constructor
  · intro h f
    have H' := h f
    rw [H,H] at H'
    exact H'
  · intro h f
    rw [H,H]
    exact h f

/-- Literal source full-environment refutation by the negative-square
    concave test, without even the standard order-characterization premise. -/
theorem pinned_direct_source_refutation (n : ℕ) :
    ∃ p q : Law ℤ, Supported 1 p ∧ Supported 1 q ∧ SymUnimodal p ∧ SymUnimodal q ∧
      MajorizedK 1 p q ∧ ¬SourceFullUniversal (n+1) p q := by
  -- Use the explicitly constructed p0,q0 (strict coefficients checked separately).
  refine ⟨p0,q0,threeLaw_support _ _ _ _ _,threeLaw_support _ _ _ _ _,
    three_sym_unimodal _ _ _ _ _ (by norm_num),three_sym_unimodal _ _ _ _ _ (by norm_num),
    majorized_example,?_⟩
  intro h
  let μ := periodicMeasure n (altRow (1/2))
  letI : IsProbabilityMeasure μ := periodic_probability n _
  have H := h (μ.map (extendEnv (n+1)))
    (Measure.isProbabilityMeasure_map (extend_measurable (n+1)).aemeasurable)
    (extend_admissible (n+1) μ (periodic_admissible n _))
  exact pinned_periodic_concave_failure n (c:=1/2) (by norm_num) (by norm_num)
    ((full_source_test_extension (n+1) μ p0 q0).mp H)

/-- The Markov counterexample extends, with no change in first-row law, to
    a genuine full environment obeying the exact original pathwise shifts. -/
theorem pinned_markov_full_witness (hEx : MarkovExistPrior) (hMix : MarkovMixPrior)
    (n : ℕ) {δ c : ℝ} (hd : 0<δ) (hδ : δ<2/11) (hc : 0<c) (h1 : c<1) :
    ∃ μ : Measure SignSeq, MarkovSpec δ μ ∧
      GeomMix (markovMeasure n c μ) (fun W i => W 0 i) ∧
      IsProbabilityMeasure ((markovMeasure n c μ).map (extendEnv (n+1))) ∧
      FullAdmissible (n+1) ((markovMeasure n c μ).map (extendEnv (n+1))) ∧
      ¬SourceConcaveCompare ((markovMeasure n c μ).map (extendEnv (n+1)))
        (fun W => partition q0 (restrictEnv (n+1) W))
        (fun W => partition p0 (restrictEnv (n+1) W)) := by
  obtain ⟨μ,hM,hprob,hAd,hmix,hbound,hn⟩ :=
    pinned_markov_concave_failure hEx hMix n hd hδ hc h1
  letI : IsProbabilityMeasure (markovMeasure n c μ) := hprob
  exact ⟨μ,hM,hmix,Measure.isProbabilityMeasure_map (extend_measurable _).aemeasurable,
    extend_admissible _ _ hAd,fun h => hn ((full_source_test_extension _ _ p0 q0).mp h)⟩

end
end Junk

