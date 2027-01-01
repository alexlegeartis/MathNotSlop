import Basic
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Topology Metric Set
namespace BM

theorem determine {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) :
    μ = ν := by
  have key : ∀ S : Set X, IsClosed S → μ S = ν S := by
    intro S hs
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp
    let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
    have hr : ∀ n, 0 < r n := by intro n; unfold r; positivity
    let g := fun (n : ℕ) (x : X) => max (r n - infDist x S) 0
    have lip : ∀ n, LipschitzWith 1 (g n) := by
      intro n
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have e := (lipschitz_infDist_pt S).dist_le_mul x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le] at e ⊢
      unfold g
      have d := dist_nonneg (x := x) (y := y)
      simp only [max_def]; split_ifs <;> constructor <;> linarith
    let F := fun n x => (r n)⁻¹ • g n x
    have lim (ρ : Measure X) [IsFiniteMeasure ρ] :
        Tendsto (fun n => ∫ x, F n x ∂ρ) atTop (𝓝 (ρ.real S)) := by
      rw [← integral_indicator_one hs.measurableSet]
      apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      · intro n
        exact ( (continuous_const : Continuous (fun _ : X => (r n)⁻¹)).smul (lip n).continuous).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        apply Eventually.of_forall
        intro x
        change ‖(r n)⁻¹ * g n x‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hr n).le)
          (le_max_right _ _)), inv_mul_le_iff₀ (hr n), mul_one]
        exact max_le (sub_le_self _ infDist_nonneg) (hr n).le
      · apply Eventually.of_forall
        intro x
        by_cases hx : x ∈ S
        · simp [F,g,infDist_zero_of_mem hx, max_eq_left (hr _).le, (hr _).ne',hx,smul_eq_mul]
        · rw [Set.indicator_of_notMem hx]
          have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          apply tendsto_const_nhds.congr'
          filter_upwards [hlim.eventually (gt_mem_nhds ((hs.notMem_iff_infDist_pos hn).mp hx))] with n hlt
          simp [F,g,max_eq_right (sub_nonpos.mpr (le_of_lt hlt))]
    have he : (fun n => ∫ x, F n x ∂μ) = (fun n => ∫ x, F n x ∂ν) := by
      funext n
      simp only [F, integral_smul, h (g n) (lip n)]
    have hl := lim μ
    rw [he] at hl
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ S) (measure_ne_top ν S)).mp
      (tendsto_nhds_unique hl (lim ν))
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
  · exact fun F hF => key F hF
  · exact key _ isClosed_univ
  · rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
end BM
