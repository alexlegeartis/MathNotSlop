module

public import Weiss.Identification

/-!
# A counterexample to Haak–van Neerven (2012), Conjecture 5.3

Take the real Hilbert space H = ℓ², drift -L and diffusion B. Complex
spectral parameters act on the complexification HC. Theorem
`original_counterexample` packages the hypotheses, (c), ¬(b), ¬(a) and the
Hilbert–Schmidt strengthening. The last conjunct concerns the distinct
condition (1.2) of Abreu–Haak–van Neerven (2013).

See README.md for a declaration-by-declaration guide.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped lp InnerProductSpace

namespace Weiss

lemma semigroup_zero : S 0 = 1 := by
  unfold S
  rw [zero_smul, NormedSpace.exp_zero]

lemma semigroup_continuous : Continuous S := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (-L) t).continuousAt

lemma embed_isometry : Isometry embed := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (squares (embed x)).unique
  exact (squares x).congr_fun (by intro i; simp)

lemma root_injective : Function.Injective root := by
  intro x y h
  apply (injective_dense L_positive strict_L).1
  rw [← root_sq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]

/-- Explicit witnesses for the setting of Conjecture 5.3. The spectral
calculus is the unital algebra homomorphism `calculus` on all bounded
symbols. H and HC carry mathlib's complete inner product space structures. -/
structure DriftFacts : Prop where
  basis : Nonempty (HilbertBasis ℕ ℝ H)
  cotype : ∀ (n : ℕ) (x : Fin n → H),
    ∑ ω : Fin n → Bool, ‖∑ i, sign (ω i) • x i‖^2 =
      (Fintype.card (Fin n → Bool) : ℝ) * ∑ i, ‖x i‖^2
  positive : L.IsPositive
  faithful : Function.Injective L ∧ DenseRange L
  inclusion : Isometry embed
  complexified : ∀ x, LC (embed x) = embed (L x)
  sectorial_zero : SectorialZero LC
  coordinate : ∃ d : Symbols, (∀ i, d i = a i) ∧ calculus d = LC
  spectral : ∀ (d : Symbols) (x : HC) (i : ℕ), calculus d x i = d i * x i
  bounded : ∀ d : Symbols, ‖calculus d‖ ≤ ‖d‖
  holomorphic : ∀ θ : ℝ, 0 < θ → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (sector θ) →
    ∀ C : ℝ, (∀ z ∈ sector θ, ‖f z‖ ≤ C) →
    ∃ d : Symbols, (∀ i, d i = f (a i)) ∧ ‖calculus d‖ ≤ C
  at_zero : S 0 = 1
  continuous : Continuous S
  semigroup_law : ∀ t s, S (t + s) = S t ∘L S s
  contraction_law : ∀ {t : ℝ}, 0 ≤ t → ‖S t‖ ≤ 1
  derivative : HasDerivAt S (-L) 0
  inverse : ∀ z : Right,
    (z.val • ContinuousLinearMap.id ℂ HC + LC) ∘L res z = ContinuousLinearMap.id ℂ HC ∧
    res z ∘L (z.val • ContinuousLinearMap.id ℂ HC + LC) = ContinuousLinearMap.id ℂ HC
  scaled_resolvent : ∀ z : Right,
    T z = ((z.val.sqrt • res z).restrictScalars ℝ).comp (embed.comp B)
  positive_root : root.IsPositive ∧ root ∘L root = L ∧ Function.Injective root

/-- Positive trace class is tested by the sum of the diagonal entries.
Finite-time existence uses an actual isonormal noise and H-valued L² convolution. -/
structure NoiseFacts : Prop where
  positive : B.IsPositive
  faithful : Function.Injective B ∧ DenseRange B
  trace : ∀ u : HilbertBasis ℕ ℝ H,
    HasSum (fun k => inner ℝ (B (u k)) (u k)) (1 + ‖b‖ ^ 2)
  hs : Summable (fun i => ‖B (unitVec ℝ i)‖ ^ 2)
  not_commuting : L ∘L B ≠ B ∘L L
  rows : ∀ t i u, row t i u = (S (t-u) ∘L B).adjoint (unitVec ℝ i)
  exists_solution : ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω,
    IsProbabilityMeasure P ∧ ∃ W : Isonormal K P, ∃ Y, Mild W Y
  unique : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Isonormal K P} {Y Z : ℝ → Lp H 2 P}, Mild W Y → Mild W Z →
      ∀ t : ℝ, 0 ≤ t → Y t = Z t

theorem original_counterexample :
    DriftFacts ∧ NoiseFacts ∧
    UniformGamma T ∧
    (∀ θ : ℝ, 0 < θ → ∀ hθ : θ < Real.pi/2, UniformGamma (onSector θ hθ)) ∧
    B (unitVec ℝ 0) ∉ Set.range root ∧ ¬ HalfRadonifying ∧
    (¬ ∃ μ : Measure H, Invariant μ) ∧
    (∀ z j, columns z j = T z (unitVec ℝ j)) ∧
    IsCompact (closure (Set.range columns)) ∧
    (∀ {F : Filter Right}, Tendsto (fun z : Right => ‖z.val‖) F (𝓝 0) ∨
        Tendsto (fun z : Right => ‖z.val‖) F atTop → Tendsto columns F (𝓝 0)) ∧
    ¬ Summable (fun k : ℤ => ‖columns (dyadic k)‖ ^ 2) := by
  exact ⟨⟨⟨⟨LinearIsometryEquiv.refl ℝ H⟩⟩, cotype_two, L_positive,
    injective_dense L_positive strict_L, embed_isometry, complexifies, sectorial, coordinate_symbol,
    calc_apply, calc_bound, holomorphic_bound, semigroup_zero, semigroup_continuous,
    semigroup, contraction, generator,
    resolvent, fun _ => rfl, root_positive, root_sq, root_injective⟩,
    ⟨B_positive, injective_dense B_positive strict_B, trace_B, HS_B, noncommuting,
    row_adjoint, finite_time, mild_unique⟩, uniform, all_sectors, range_obstruction,
    no_half, no_invariant, columns_apply, compact_HS, ends, dyadic_fails⟩

#print axioms Weiss.original_counterexample
#print axioms Weiss.dyadic_gaussian_fails

end Weiss
