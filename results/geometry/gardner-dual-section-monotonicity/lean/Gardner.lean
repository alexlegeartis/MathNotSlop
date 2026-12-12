import Geometry

namespace GardnerSection
open MeasureTheory

noncomputable def zonal (n z : ℝ) : ℝ :=
  z^4-6*z^2/(n+4)+3/((n+2)*(n+4))

noncomputable def radius {S : Type*} (n t : ℝ) (coordinate : S → ℝ) : S → ℝ :=
  fun u => 1+t*zonal n (coordinate u)

noncomputable def sectionRatio {Ω S : Type*} [MeasurableSpace S]
    (σ : Ω → Measure S) (n : ℝ) (j : ℕ) (coordinate : S → ℝ) :
    ℝ → Ω → ℝ :=
  fun t F => ∫ u, (radius n t coordinate u)^j ∂(σ F)

noncomputable def bodyMoment {Ω Body : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (normalizedCentralVolume : Body → Ω → ℝ) (j r : ℝ) (B : Body) :=
  Real.rpow (∫ F, Real.rpow (normalizedCentralVolume B F) r ∂μ) (1/(r*j))

structure RadialBodyInputs {S M K Body : Type*} [MeasurableSpace S]
    (σM : M → Measure S) (σK : K → Measure S)
    (n : ℝ) (m k : ℕ) (coordinate : S → ℝ)
    (radialBody : (S → ℝ) → Body) (volM : Body → M → ℝ) (volK : Body → K → ℝ)
    (SmoothOriginSymmetricStrictlyConvex : Body → Prop) where
  η : ℝ
  ηpos : 0 < η
  regular : ∀ t, |t| < η → SmoothOriginSymmetricStrictlyConvex (radialBody (radius n t coordinate))
  polarM : ∀ t, |t| < η →
    volM (radialBody (radius n t coordinate)) = sectionRatio σM n m coordinate t
  polarK : ∀ t, |t| < η →
    volK (radialBody (radius n t coordinate)) = sectionRatio σK n k coordinate t

/-- Abstract integral-geometry interface: each nonzero sufficiently small perturbation reverses the inequality. -/
theorem gardner_counterexample {M K S Body : Type*}
    [MeasurableSpace M] [MeasurableSpace K] [MeasurableSpace S]
    (μ : Measure M) (ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σM : M → Measure S) (σK : K → Measure S) (coordinate : S → ℝ)
    (radialBody : (S → ℝ) → Body) (volM : Body → M → ℝ) (volK : Body → K → ℝ)
    (SmoothOriginSymmetricStrictlyConvex : Body → Prop)
    {n r : ℝ} {m k : ℕ}
    (hn : 1 < n) (hm : 0 < m) (hmk : m < k) (hr : 0 < r)
    (test : n^2-1 < 3*(r-1)*((n+2)*(n+4)/(((m:ℝ)+2)*((k:ℝ)+2))-1))
    (GM : GeometricSection μ σM (fun u => zonal n (coordinate u)) n m r
      (sectionRatio σM n m coordinate))
    (GK : GeometricSection ν σK (fun u => zonal n (coordinate u)) n k r
      (sectionRatio σK n k coordinate))
    (RB : RadialBodyInputs σM σK n m k coordinate radialBody volM volK
      SmoothOriginSymmetricStrictlyConvex) :
    ∃ ε > 0, ∀ t, 0 < |t| → |t| < ε →
      let B := radialBody (radius n t coordinate)
      SmoothOriginSymmetricStrictlyConvex B ∧
        bodyMoment ν volK k r B < bodyMoment μ volM m r B := by
  let Good := fun t => SmoothOriginSymmetricStrictlyConvex (radialBody (radius n t coordinate))
  obtain ⟨ε,hε,H⟩ := gardner_radial_strict μ ν σM σK (fun u => zonal n (coordinate u))
    hn hm hmk hr test GM GK Good ⟨RB.η,RB.ηpos,RB.regular⟩
  refine ⟨min ε RB.η,lt_min hε RB.ηpos,fun t ht hs => ?_⟩
  have E := H t ht (hs.trans_le (min_le_left _ _))
  have J := hs.trans_le (min_le_right ε RB.η)
  refine ⟨E.1,?_⟩
  unfold bodyMoment
  rw [RB.polarK t J,RB.polarM t J]
  exact E.2

theorem dimension_five_test :
    (5:ℝ)^2-1 < 3*(5-1)*((5+2)*(5+4)/((2+2)*(3+2))-1) := by norm_num

#print axioms gardner_counterexample
#print axioms dimension_five_test
end GardnerSection
