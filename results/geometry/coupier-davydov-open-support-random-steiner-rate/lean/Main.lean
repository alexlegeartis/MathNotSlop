import Dilation
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
universe u
namespace Steiner
noncomputable section

/-- All the displayed clauses of Note 2100, with common constants chosen
before the law, initial convex body, or probability space. The only extra
mathematical inputs are the two established support/metric facts, and the
classical centered-fiber Steiner operation with joint continuity. -/
theorem coupier_davydov_open_support_rate {d : ℕ} (hd : 2≤d)
    (sPrior : CDSupport d) (mPrior : CDVolumeLipschitz d)
    {R : ℝ} (hR : 1≤R) {θ : ℝ} (hθ : 0<θ) (hθπ : θ≤Real.pi/4) :
    ∃ c C₁ : ℝ, 0<c ∧ 0<C₁ ∧
      ∀ (S : SteinerOp (show 0<d by omega) R) (ν : Measure (Sphere d)) [IsProbabilityMeasure ν] (a : Sphere d),
        cap a θ⊆ν.support →
        (∀ s>0, 0<q ν a θ s) ∧
        (∀ K : State d R, c*(deficit K.val)^(3*d)*q ν a θ (c*deficit K.val) ≤
          ∫ v,loss S v K ∂ν) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (U : ℕ→Ω→Sphere d), IID μ ν U → ∀ K0 : State d R,
          TailBound S K0 μ U (q ν a θ) c ∧
          Monotone (cutoff d (q ν a θ) c (deficit K0.val)) ∧
          (∀ᵐ ω ∂μ, ∀ᶠ j : ℕ in atTop,
            ∀ n≥cutoff d (q ν a θ) c (deficit K0.val) j,
              dist (traj S K0 U n ω).val (B d) ≤ C₁*(epsilonJ j)^rootExponent d) ∧
          (∀ b s0 β : ℝ, 0<b → 0<s0 → 0≤β →
            (∀ s, 0<s → s<s0 → b*s^β≤q ν a θ s) →
            ∃ C : ℝ, 0<C ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
                dist (traj S K0 U n ω).val (B d)≤C*(logRatio n)^finalExponent d β) := by
  have hd0 : 0<d := by omega
  obtain ⟨c,hc,hdrift⟩ := quantitative_drift hd0 sPrior mPrior hR hθ hθπ
  refine ⟨c,houseConst d R,hc,houseConst_pos hd0 hR,?_⟩
  intro S ν hν a hcap
  have hQ (s : ℝ) (hs : 0<s) : 0<q ν a θ s := q_pos ν a θ s hs hcap
  refine ⟨hQ,?_ ,?_⟩
  · intro K
    have hE := deficit_nonneg K.property
    by_cases hz : deficit K.val=0
    · rw [hz,zero_pow (by omega : 3*d ≠ 0)]
      simp only [mul_zero,zero_mul]
      exact integral_nonneg (fun v=>loss_nonneg hR S v K)
    · exact hdrift S ν a K _ (lt_of_le_of_ne hE (Ne.symm hz)) le_rfl
  · intro Ω mΩ μ hμ U hU K0
    have hTail := tail_from_drift hR S mPrior a θ hcap hc (hdrift S ν a) μ U hU K0
    refine ⟨hTail,cutoff_mono hc (deficit_nonneg K0.property) hQ (q_mono ν a θ),
      law_rate hR S K0 μ U _ hc hQ hTail,?_⟩
    intro b s0 β hb hs0 hβ hsmall
    exact power_rate hR S K0 μ U _ hc hQ (q_mono ν a θ) hTail hb hs0 hβ hsmall

-- Exact auxiliary claims and source-facing theorem, kernel audit.
#print axioms volume_gap_const
#print axioms deficit_lower
#print axioms deficit_upper
#print axioms fiber_scalar
#print axioms coord_preserving
#print axioms section_fubini
#print axioms fiber_loss_bound
#print axioms loss_dist
#print axioms cap_osc
#print axioms cap_good
#print axioms cap_from_open_support
#print axioms q_pos
#print axioms quantitative_drift
#print axioms split_prefix_map
#print axioms expected_step
#print axioms tail_bound
#print axioms cutoff_formula
#print axioms law_rate
#print axioms power_rate
#print axioms finalExponent_formula
#print axioms normalize_body
#print axioms centered_unique
#print axioms scale_volume
#print axioms scale_dist
#print axioms scaled_trajectory
#print axioms coupier_davydov_open_support_rate

end
end Steiner
