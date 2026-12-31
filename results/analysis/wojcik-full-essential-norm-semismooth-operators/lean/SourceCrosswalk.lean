import Classification

set_option linter.unusedSectionVars false
open Set Filter Topology Submodule
open scoped InnerProductSpace
namespace Wojcik

section ExactDerivativeConvention
variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem rhoPlus_tendsto (x y : X) :
    Tendsto (fun t : ℝ=>‖x‖*rawSlope 𝕜 x y t) (𝓝[>] (0:ℝ)) (𝓝 (rhoPlus 𝕜 x y)) :=
  tendsto_const_nhds.mul (rawPlus_tendsto 𝕜 x y)

theorem rhoMinus_tendsto (x y : X) :
    Tendsto (fun t : ℝ=>‖x‖*rawSlope 𝕜 x y t) (𝓝[<] (0:ℝ)) (𝓝 (rhoMinus 𝕜 x y)) :=
  tendsto_const_nhds.mul (rawMinus_tendsto 𝕜 x y)

end ExactDerivativeConvention

theorem rawSlope_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) (t : ℝ) : rawSlope ℝ x y t=(‖x+t•y‖-‖x‖)/t := by
  simp [rawSlope]

section HilbertDomain
variable {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem three_norming_span_properties (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) :
    (∀ i j : ℕ, i<3→j<3→i≠j→normingSpan A hA hnz i ⟂ normingSpan A hA hnz j) ∧
    ∀ j : ℕ, j<3→‖A.comp (normingSpan A hA hnz j).starProjection‖=‖A‖ := by
  refine ⟨normingSpan_ortho A hA hnz,?_⟩
  intro j hj
  exact normingSpace_proj_norm A _ (normingSpan_is_norming A hA hnz j)

/-- Exact classification of the full-essential-norm stratum, with the
distance to the actual compact operators displayed in the statement. -/
theorem full_essential_literal (A : H →L[𝕜] E) :
    (Metric.infDist A {K : H →L[𝕜] E | IsCompactOperator K}=‖A‖ ∧ SemiSmooth 𝕜 A) ↔ A=0 := by
  constructor
  · rintro ⟨h,hS⟩
    exact (full_essential_semismooth_iff_zero A h).mp hS
  · intro h
    subst A
    exact zero_full_essential_semismooth

end HilbertDomain

section OriginalRealSource
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Wójcik (2020) Section 4, p. 958, precisely the equality case.
No external theorem argument and no dimension restriction are needed. -/
theorem original_real_problem (A : H →L[ℝ] E)
    (h : Metric.infDist A {K : H →L[ℝ] E | IsCompactOperator K}=‖A‖) :
    SemiSmooth ℝ A↔A=0 :=
  full_essential_semismooth_iff_zero A h

end OriginalRealSource
end Wojcik

