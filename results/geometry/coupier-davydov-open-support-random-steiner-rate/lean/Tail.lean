import Expected
import Drift
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
universe u
namespace Steiner
noncomputable section

def TailBound {d} {R} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U : ℕ→Ω→Sphere d)
    (Q : ℝ→ℝ) (c : ℝ) : Prop :=
  ∀ n : ℕ, 0<n → ∀ ε : ℝ, 0<ε →
    μ.real {ω | ε≤energy S K0 U n ω} ≤
      deficit K0.val/((n:ℝ)*c*ε^(3*d)*Q (c*ε))

theorem tail_from_drift {d} {R} (hR : 1≤R) {hd : 0<d} (S : SteinerOp hd R)
    (mPrior : CDVolumeLipschitz d) {ν : Measure (Sphere d)} [IsProbabilityMeasure ν]
    (a : Sphere d) (θ : ℝ) (hcap : cap a θ ⊆ ν.support)
    {c : ℝ} (hc : 0<c)
    (hdrift : ∀ (K : State d R) (ε : ℝ), 0<ε → ε≤deficit K.val →
      c*ε^(3*d)*q ν a θ (c*ε)≤∫ v,loss S v K ∂ν)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ→Ω→Sphere d) (hU : IID μ ν U) (K0 : State d R) :
    TailBound S K0 μ U (q ν a θ) c := by
  intro n hn ε hε
  let α := c*ε^(3*d)*q ν a θ (c*ε)
  let D := fun n => ∫ ω,energy S K0 U n ω ∂μ
  let p := fun n => μ.real {ω | ε≤energy S K0 U n ω}
  have hα : 0<α := by
    exact mul_pos (mul_pos hc (pow_pos hε _)) (q_pos ν a θ _ (mul_pos hc hε) hcap)
  have hD (n) : 0≤D n := integral_nonneg (energy_nonneg S K0 U n)
  have hp : Antitone p := by
    intro i j hij
    apply measureReal_mono _ (measure_ne_top μ _)
    intro ω hω
    exact hω.trans (energy_antitone hR S K0 U ω hij)
  have hdec (n) : α*p n≤D n-D (n+1) :=
    expected_step S K0 mPrior hR hU n hα.le (fun K hK=>hdrift K ε hε hK)
  have he : D 0=deficit K0.val := by
    change (∫ ω,deficit K0.val ∂μ) = _
    simp
  have hh := drift_tail_bound hα hD hp hdec n hn
  rw [he] at hh
  change p n ≤ _
  dsimp [α] at hh
  simpa only [mul_assoc] using hh

theorem tail_bound {d} (hd : 0<d) (sPrior : CDSupport d) (mPrior : CDVolumeLipschitz d)
    {R} (hR : 1≤R) {θ : ℝ} (hθ : 0<θ) (hθπ : θ≤Real.pi/4) :
    ∃ c : ℝ, 0<c ∧ ∀ (S : SteinerOp hd R) (ν : Measure (Sphere d)) [IsProbabilityMeasure ν] (a : Sphere d),
      cap a θ ⊆ ν.support → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (U : ℕ→Ω→Sphere d) (hU : IID μ ν U) (K0 : State d R),
      TailBound S K0 μ U (q ν a θ) c := by
  obtain ⟨c,hc,hdrift⟩ := quantitative_drift hd sPrior mPrior hR hθ hθπ
  refine ⟨c,hc,?_⟩
  intro S ν hν a hcap Ω mΩ μ hμ U hU K0
  exact tail_from_drift hR S mPrior a θ hcap hc (hdrift S ν a) μ U hU K0

end
end Steiner
