import Projected
import Normalized

namespace GardnerSection
open MeasureTheory

structure SectionData {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n j r : ℝ) (V : ℝ → Ω → ℝ) where
  q : Ω → ℝ
  b : Ω → ℝ
  i1 : Integrable q μ
  i2 : Integrable (fun w => q w^2) μ
  i3 : Integrable (fun w => q w^3) μ
  i4 : Integrable (fun w => q w^4) μ
  h1 : ∫ w, q w ∂μ = m1 n j
  h2 : ∫ w, q w^2 ∂μ = m2 n j
  h3 : ∫ w, q w^3 ∂μ = m3 n j
  h4 : ∫ w, q w^4 ∂μ = m4 n j
  hb : Integrable b μ
  meanB : ∫ w, b w ∂μ = j*(j-1)/2 * U n
  δ : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  E : ℝ
  hδ : 0 < δ
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hD : 0 < D
  hE : 0 ≤ E
  aBound : ∀ᵐ w ∂μ, |poly n j (q w)| ≤ A
  bBound : ∀ᵐ w ∂μ, |b w| ≤ B
  iV : ∀ t, |t| < δ → Integrable (fun w => Real.rpow (V t w) r) μ
  sectionJet : ∀ t, |t| < δ → ∀ᵐ w ∂μ,
    |V t w - 1 - poly n j (q w)*t - b w*t^2| ≤ C*|t|^3
  powJet : PowTaylor r D E
  rootJet : PowTaylor (1/(r*j)) D E

theorem section_expansion_from_data {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {V : ℝ → Ω → ℝ} {n j r : ℝ}
    (hn : 1 < n) (hj : 0 < j) (hr : 0 < r) (S : SectionData μ n j r V) :
    ∃ η > 0, ∃ L ≥ 0, ∀ t, |t| < η →
    |normMoment μ V j r t-1-sectionCoeff n j r*t^2| ≤ L*|t|^3 := by
  let a := fun w => poly n j (S.q w)
  have ia : Integrable a μ :=
    ((S.i2.const_mul (cA j)).add (S.i1.const_mul (cB n))).add (integrable_const (cC n j))
  let p := cA j
  let d := cB n
  let c := cC n j
  have ha2 : Integrable (fun w => (a w)^2) μ := by
    have H (w : Ω) : a w ^ 2 =
        p^2*S.q w^4+2*p*d*S.q w^3+(d^2+2*p*c)*S.q w^2+2*d*c*S.q w+c^2 := by
      change (p*(S.q w)^2+d*S.q w+c)^2 = _
      ring
    simp only [H]
    exact (((S.i4.const_mul (p^2)).add (S.i3.const_mul (2*p*d))).add
      (S.i2.const_mul (d^2+2*p*c))).add (S.i1.const_mul (2*d*c)) |>.add (integrable_const _)
  exact norm_moment_expansion μ hj hr S.hδ S.hD S.hC S.hE ia S.hb ha2 S.aBound S.bBound
    S.hA S.hB (poly_mean μ hn hj S.i1 S.i2 S.h1 S.h2) S.meanB
    (poly_sq_mean μ S.i1 S.i2 S.i3 S.i4 S.h1 S.h2 S.h3 S.h4)
    S.iV S.sectionJet S.powJet S.rootJet

theorem strict_from_section_data {M K : Type*} [MeasurableSpace M] [MeasurableSpace K]
    (μ : Measure M) (ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {VM : ℝ → M → ℝ} {VK : ℝ → K → ℝ} {n m k r : ℝ}
    (hn : 1 < n) (hm : 0 < m) (hmk : m < k) (hr : 0 < r)
    (test : n^2-1 < 3*(r-1)*((n+2)*(n+4)/((m+2)*(k+2))-1))
    (SM : SectionData μ n m r VM) (SK : SectionData ν n k r VK) :
    ∃ ε > 0, ∀ t, 0 < |t| → |t| < ε →
      normMoment ν VK k r t < normMoment μ VM m r t :=
  strict_from_moment_expansions (normMoment μ VM m r) (normMoment ν VK k r)
    _ _ (negative_difference hn hm hmk test)
    (section_expansion_from_data μ hn hm hr SM)
    (section_expansion_from_data ν hn (hm.trans hmk) hr SK)

#print axioms strict_from_section_data
end GardnerSection
