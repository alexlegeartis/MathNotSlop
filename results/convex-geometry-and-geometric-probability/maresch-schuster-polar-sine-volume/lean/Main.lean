import VolumeCompare
import CrossAdmissible
open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Set Finset
namespace MS
noncomputable section

/-- All positive integer moments of the sine-transform deficit are bounded
by the corresponding moments for the genuine half-Dirac cross measure. -/
theorem sine_deficit_moments (prior : SpanningInput) (cub : CubatureInput) (series : SqrtSeriesInput)
    {n : ℕ} (hn : 2≤n) (D : AngularData n) (μ : Measure (U n)) [IsFiniteMeasure μ]
    (hi : IsoMeasure μ) (he : EvenMeasure μ) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    (∀ m : ℕ, (∫ x : U n,((n:ℝ)-sineGauge μ (x:E n))^m ∂D.σ) ≤
      ∫ x : U n,((n:ℝ)-sineGauge (crossLaw b) (x:E n))^m ∂D.σ) ∧
    ((∫ x : U n,((n:ℝ)-sineGauge μ (x:E n))^2 ∂D.σ) =
      (∫ x : U n,((n:ℝ)-sineGauge (crossLaw b) (x:E n))^2 ∂D.σ) ↔
      ∃ c : OrthonormalBasis (Fin n) ℝ (E n),μ=crossLaw c) := by
  obtain ⟨B⟩ := series
  have hF (x : U n) : (n:ℝ)-sineGauge μ (x:E n)=total B (AF μ) x := by rw [sine_sphere cub B μ hi x]; ring
  have hG (x : U n) : (n:ℝ)-sineGauge (crossLaw b) (x:E n)=total B (BF b) x := by
    rw [cross_actual_gauge,basis_sphere B b x]; ring
  simp_rw [hF,hG]
  rw [←cross_exact hi he]
  constructor
  · exact deficit_cmp prior D cub B μ hi (by omega) b
  · constructor
    · intro h
      by_contra hc
      exact (deficit_strict prior D cub B μ hi (by omega) b hc).ne h
    · intro hc
      exact deficit_eq_cross prior D B μ hi (by omega) b hc 2

/-- Sharp polar-volume conjecture, Maresch–Schuster 2011/2012. The reference
measure is admissible and equality holds exactly at cross measures,
including arbitrary orthonormal bases. -/
theorem maresch_schuster_polar (prior : SpanningInput) (cub : CubatureInput) (ang : AngularInput)
    (series : SqrtSeriesInput) (polarSeries : PolarSeriesInput)
    {n : ℕ} (hn : 2≤n) (μ : Measure (U n)) [IsFiniteMeasure μ]
    (hi : IsoMeasure μ) (he : EvenMeasure μ) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    IsoMeasure (crossLaw b) ∧ EvenMeasure (crossLaw b) ∧
    sinePolarVol μ≤sinePolarVol (crossLaw b) ∧
    (sinePolarVol μ=sinePolarVol (crossLaw b) ↔
      ∃ c : OrthonormalBasis (Fin n) ℝ (E n),μ=crossLaw c) := by
  obtain ⟨D⟩ := ang n hn
  obtain ⟨B⟩ := series
  obtain ⟨C⟩ := polarSeries n hn
  have h : sinePolarVol (crossLaw b)=basisPolarVol b := by
    unfold sinePolarVol basisPolarVol
    simp_rw [cross_actual_gauge]
  rw [h,←cross_exact hi he]
  exact ⟨crossLaw_iso b,crossLaw_even b,polar_compare hn D B C cub prior μ hi b⟩

/-- The basis-free extremizer criterion; no existence of an optimizer is presupposed. -/
theorem maresch_schuster_maximizers (prior : SpanningInput) (cub : CubatureInput) (ang : AngularInput)
    (series : SqrtSeriesInput) (polarSeries : PolarSeriesInput)
    {n : ℕ} (hn : 2≤n) (μ : Measure (U n)) [IsFiniteMeasure μ]
    (hi : IsoMeasure μ) (he : EvenMeasure μ) :
    (∀ ν : Measure (U n), ∀ [IsFiniteMeasure ν], IsoMeasure ν → EvenMeasure ν →
      sinePolarVol ν≤sinePolarVol μ) ↔
      ∃ c : OrthonormalBasis (Fin n) ℝ (E n),μ=crossLaw c := by
  constructor
  · intro h
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have H := maresch_schuster_polar prior cub ang series polarSeries hn μ hi he b
    exact H.2.2.2.mp (le_antisymm H.2.2.1 (h _ H.1 H.2.1))
  · rintro ⟨b,rfl⟩ ν _ hν eν
    exact (maresch_schuster_polar prior cub ang series polarSeries hn ν hν eν b).2.2.1

#print axioms MS.anchored_bound
#print axioms MS.connected_bound
#print axioms MS.graph_compare
#print axioms MS.mixed_compare
#print axioms MS.mixed_strict_two
#print axioms MS.cross_exact
#print axioms MS.sine_deficit_moments
#print axioms MS.maresch_schuster_polar
#print axioms MS.maresch_schuster_maximizers
end
end MS
