import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.ContinuousMap.Basic
open Set Filter MeasureTheory
open scoped Topology
namespace Tabor
noncomputable section

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

def closedApprox (F : Set Z) (n : ℕ) : C(Z,ℝ) :=
  ⟨fun x=> max 0 (1-(n:ℝ)*Metric.infDist x F),by
    exact continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))⟩

theorem closedApprox_bound (F : Set Z) (n : ℕ) (x : Z) : ‖closedApprox F n x‖≤1 := by
  change ‖max 0 (1-(n:ℝ)*Metric.infDist x F)‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  apply max_le (by norm_num)
  have H := mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (Metric.infDist_nonneg : 0≤Metric.infDist x F)
  linarith

theorem closedApprox_tendsto {F : Set Z} (hF : IsClosed F) (hne : F.Nonempty) (x : Z) :
  Tendsto (fun n=>closedApprox F n x) atTop (𝓝 (F.indicator (1:Z→ℝ) x)) := by
  by_cases hx : x∈F
  · simp [Set.indicator_of_mem hx,closedApprox,Metric.infDist_zero_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hp : 0<Metric.infDist x F:=(hF.notMem_iff_infDist_pos hne).mp hx
    obtain ⟨N,hN⟩:=exists_nat_ge (1/Metric.infDist x F)
    have hEv : (fun _ : ℕ=>(0:ℝ))=ᶠ[atTop](fun n=>closedApprox F n x) := by
      refine Filter.eventually_atTop.2 ⟨N,?_⟩
      intro n hn
      have H : 1/Metric.infDist x F≤(n:ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have H' := (div_le_iff₀ hp).mp H
      change 0=max 0 (1-(n:ℝ)*Metric.infDist x F)
      rw [max_eq_left (by linarith : 1-(n:ℝ)*Metric.infDist x F≤0)]
    exact tendsto_const_nhds.congr' hEv

theorem closedApprox_integral_tendsto (μ : Measure Z) [IsFiniteMeasure μ]
    {F : Set Z} (hF : IsClosed F) (hne : F.Nonempty) :
    Tendsto (fun n=>∫ x,closedApprox F n x ∂μ) atTop (𝓝 (μ.real F)) := by
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n x=>closedApprox F n x)
    (f:=F.indicator 1) (fun _ : Z=>(1:ℝ))
    (fun n=>(closedApprox F n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n=>ae_of_all _ (closedApprox_bound F n))
    (ae_of_all _ (closedApprox_tendsto hF hne))
  rwa [integral_indicator_one hF.measurableSet] at H

/-- Finite Borel measures on metric spaces coincide when all continuous
real functions have equal integrals and the bounded approximants are covered.
Proved directly by metric cutoffs and dominated convergence. -/
theorem measure_unique_continuous (ν μ : Measure Z) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (heq : ∀ f : C(Z,ℝ),(∫ x,f x ∂ν)=(∫ x,f x ∂μ)) : ν=μ := by
  have heqC (F : Set Z) (hF : IsClosed F) : ν F=μ F := by
    by_cases hne : F.Nonempty
    · have hν:=closedApprox_integral_tendsto ν hF hne
      have hμ:=closedApprox_integral_tendsto μ hF hne
      have H : ν.real F=μ.real F := tendsto_nhds_unique_of_eventuallyEq hν hμ
        (Filter.Eventually.of_forall (fun n=>heq (closedApprox F n)))
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν F) (measure_ne_top μ F)).mp H
    · have h0 : F=∅:=not_nonempty_iff_eq_empty.mp hne
      simp [h0]
  exact ext_of_generate_finite {F|IsClosed F}
    (by rw [BorelSpace.measurable_eq (α:=Z),borel_eq_generateFrom_isClosed]) isPiSystem_isClosed
    heqC (heqC univ isClosed_univ)

end
end Tabor
