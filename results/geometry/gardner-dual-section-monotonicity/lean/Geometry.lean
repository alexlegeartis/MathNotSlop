import Radial

namespace GardnerSection
open MeasureTheory

/-- Raw normalized spherical integrals and the input facts from integral geometry. -/
structure GeometricSection {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) (σ : Ω → Measure S) (Y : S → ℝ)
    (n : ℝ) (j : ℕ) (r : ℝ) (V : ℝ → Ω → ℝ) where
  q : Ω → ℝ
  i1 : Integrable q μ
  i2 : Integrable (fun w => q w^2) μ
  i3 : Integrable (fun w => q w^3) μ
  i4 : Integrable (fun w => q w^4) μ
  h1 : ∫ w, q w ∂μ = m1 n j
  h2 : ∫ w, q w^2 ∂μ = m2 n j
  h3 : ∫ w, q w^3 ∂μ = m3 n j
  h4 : ∫ w, q w^4 ∂μ = m4 n j
  prob : ∀ F, IsProbabilityMeasure (σ F)
  M : ℝ
  bound : ∀ u, |Y u| ≤ M
  nonneg : 0 ≤ M
  iY : ∀ F, Integrable Y (σ F)
  iY2 : ∀ F, Integrable (fun u => Y u^2) (σ F)
  iPow : ∀ F t, Integrable (fun u => (1+t*Y u)^j) (σ F)
  iV : ∀ t, Integrable (fun F => Real.rpow (V t F) r) μ
  iSecond : Integrable (fun F => ∫ u, Y u^2 ∂(σ F)) μ
  sectionVolume : ∀ F t, V t F = ∫ u, (1+t*Y u)^j ∂(σ F)
  projectedMoment : ∀ F, (j:ℝ)*(∫ u, Y u ∂(σ F)) = poly n j (q F)
  sphereSecondAverage : ∫ F, (∫ u, Y u^2 ∂(σ F)) ∂μ = U n
  D : ℝ
  E : ℝ
  hD : 0 < D
  hE : 0 ≤ E
  powJet : PowTaylor r D E
  rootJet : PowTaylor (1/(r*j)) D E

theorem abs_average {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : S → ℝ} (hf : Integrable f μ)
    {A : ℝ} (hA : ∀ u, |f u| ≤ A) : |∫ u, f u ∂μ| ≤ A := by
  calc
    _ ≤ ∫ u, |f u| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : S, A ∂μ :=
      integral_mono_ae hf.abs (integrable_const _) (Filter.Eventually.of_forall hA)
    _ = _ := by simp

noncomputable def sectionData_of_geometry {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) (σ : Ω → Measure S) (Y : S → ℝ)
    {n : ℝ} {j : ℕ} {r : ℝ} {V : ℝ → Ω → ℝ}
    (G : GeometricSection μ σ Y n j r V) :
    SectionData μ n j r V where
  q := G.q
  b := fun F => binCoeff j*(∫ u, Y u^2 ∂(σ F))
  i1 := G.i1
  i2 := G.i2
  i3 := G.i3
  i4 := G.i4
  h1 := G.h1
  h2 := G.h2
  h3 := G.h3
  h4 := G.h4
  hb := G.iSecond.const_mul _
  meanB := by
    rw [integral_const_mul, G.sphereSecondAverage]
    rfl
  δ := 1/(G.M+1)
  A := (j:ℝ)*G.M
  B := |binCoeff j| *G.M^2
  C := binErr j*G.M^3
  D := G.D
  E := G.E
  hδ := by have := G.nonneg; positivity
  hA := by have := G.nonneg; positivity
  hB := by positivity
  hC := by have := G.nonneg; exact mul_nonneg (binErr_nonneg j) (by positivity)
  hD := G.hD
  hE := G.hE
  aBound := Filter.Eventually.of_forall (fun F => by
    let := G.prob F
    rw [← G.projectedMoment F,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ))]
    exact mul_le_mul_of_nonneg_left (abs_average (σ F) (G.iY F) G.bound) (by positivity))
  bBound := Filter.Eventually.of_forall (fun F => by
    let := G.prob F
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply abs_average (σ F) (G.iY2 F)
    intro u
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (G.bound u) 2)
  iV := fun t _ => G.iV t
  sectionJet := fun t ht => Filter.Eventually.of_forall (fun F => by
    let := G.prob F
    have H : 0 < G.M+1 := by have := G.nonneg; positivity
    have h := (lt_div_iff₀ H).mp ht
    have htM : G.M*|t| ≤ 1 := by nlinarith [abs_nonneg t]
    rw [G.sectionVolume F t, ← G.projectedMoment F]
    exact radial_average_jet (σ F) j (Filter.Eventually.of_forall G.bound) htM
      (G.iY F) (G.iY2 F) (G.iPow F t))
  powJet := G.powJet
  rootJet := G.rootJet

theorem gardner_radial_strict {M K S : Type*}
    [MeasurableSpace M] [MeasurableSpace K] [MeasurableSpace S]
    (μ : Measure M) (ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σM : M → Measure S) (σK : K → Measure S) (Y : S → ℝ)
    {VM : ℝ → M → ℝ} {VK : ℝ → K → ℝ} {n r : ℝ} {m k : ℕ}
    (hn : 1 < n) (hm : 0 < m) (hmk : m < k) (hr : 0 < r)
    (test : n^2-1 < 3*(r-1)*((n+2)*(n+4)/(((m:ℝ)+2)*((k:ℝ)+2))-1))
    (GM : GeometricSection μ σM Y n m r VM) (GK : GeometricSection ν σK Y n k r VK)
    (Good : ℝ → Prop)
    (hGood : ∃ η > 0, ∀ t, |t| < η → Good t) :
    ∃ ε > 0, ∀ t, 0 < |t| → |t| < ε → Good t ∧
      normMoment ν VK k r t < normMoment μ VM m r t := by
  obtain ⟨η,hη,hG⟩ := hGood
  obtain ⟨ζ,hζ,H⟩ := strict_from_section_data μ ν hn (by exact_mod_cast hm)
    (by exact_mod_cast hmk) hr test (sectionData_of_geometry μ σM Y GM)
    (sectionData_of_geometry ν σK Y GK)
  exact ⟨min η ζ, lt_min hη hζ, fun t ht hs =>
    ⟨hG t (hs.trans_le (min_le_left _ _)), H t ht (hs.trans_le (min_le_right _ _))⟩⟩

#print axioms gardner_radial_strict
end GardnerSection
