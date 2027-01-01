import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open MeasureTheory Filter Set
open scoped Topology
theorem centralL1 (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ) (a : ℕ → ℝ) (G : ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (hG : Integrable G) (ha : Tendsto a atTop atTop)
    (lim : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (bound : ∀ᶠ i in atTop, ∀ x, |x| ≤ a i → ‖f i x‖ ≤ G x) :
    Tendsto (fun i => ∫ x : ℝ, ‖(Icc (-a i) (a i)).indicator (f i) x - g x‖)
      atTop (𝓝 0) := by
  let F := fun i => (Icc (-a i) (a i)).indicator (f i)
  have conv (x : ℝ) : Tendsto (fun i => F i x) atTop (𝓝 (g x)) := by
    apply (lim x).congr'
    filter_upwards [ha.eventually (eventually_ge_atTop |x|)] with i hi
    exact (indicator_of_mem (show x ∈ Icc (-a i) (a i) from abs_le.mp hi) (f i)).symm
  have gb (x : ℝ) : ‖g x‖ ≤ G x := by
    apply le_of_tendsto (lim x).norm
    filter_upwards [ha.eventually (eventually_ge_atTop |x|),bound] with i hi hb
    exact hb x hi
  have fb (i : ℕ) (hi:∀ x, |x|≤a i → ‖f i x‖≤G x) (x : ℝ) : ‖F i x‖ ≤ G x := by
    by_cases h : x ∈ Icc (-a i) (a i)
    · simpa [F, h] using hi x (abs_le.mpr h)
    · simpa [F, h] using (norm_nonneg _).trans (gb x)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (F := fun i x => ‖F i x - g x‖) (f := fun _ => (0 : ℝ))
    (fun x => G x + G x)
    (Eventually.of_forall fun i => (((hf i).measurable.indicator measurableSet_Icc).sub hg.measurable).norm.aestronglyMeasurable)
    (bound.mono fun i hi => Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (fb i hi x) (gb x)))
    (hG.add hG)
    (Filter.Eventually.of_forall fun x => by
      simpa using ((conv x).sub (tendsto_const_nhds (x := g x))).norm)
  simpa [F] using h
