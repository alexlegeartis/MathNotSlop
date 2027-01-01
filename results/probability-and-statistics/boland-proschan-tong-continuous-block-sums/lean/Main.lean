import CoreResult
import Smooth
import Squares

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace BlockSums

/-- Entire analytic strengthening. The only two explicit typed inputs
are the established same-dimensional convolution-preservation and
Gaussian heat-smoothing analyticity theorems. All new steps are checked. -/
theorem analytic_eventually (MO : SchurConvolution) (A : GaussianAnalyticity) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0<s ∧
      IsDensity (smoothIn s) ∧ SchurConcave (smoothIn s) ∧
      (∀ x,0<smoothIn s x) ∧ AnalyticOnNhd ℝ (smoothIn s) univ ∧
      IsDensity (smoothOut s) ∧
      Measure.map block (density (smoothIn s)) = density (smoothOut s) ∧
      ¬ HasSchurDensity (density (smoothOut s)) :=
  smooth_eventually MO A square_majorization

theorem analytic_counterexample (MO : SchurConvolution) (A : GaussianAnalyticity)
    (δ : ℝ) (hδ : 0<δ) :
    ∃ s : ℝ, 0<s ∧ s<δ ∧
      IsDensity (smoothIn s) ∧ SchurConcave (smoothIn s) ∧
      (∀ x,0<smoothIn s x) ∧ AnalyticOnNhd ℝ (smoothIn s) univ ∧
      ¬ HasSchurDensity (Measure.map block (density (smoothIn s))) := by
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), s<δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  obtain ⟨s,⟨hs,hF,hSC,hpos,hA,hG,hmap,hbad⟩,hsmall⟩ :=
    ((analytic_eventually MO A).and he).exists
  exact ⟨s,hs,hsmall,hF,hSC,hpos,hA,by rwa [hmap]⟩

theorem smooth_gap_limit :
    Tendsto (fun s : ℝ=>smoothOut s p-smoothOut s q) (𝓝[>] (0:ℝ)) (𝓝 (1/384:ℝ)) := by
  rw [← gap_value]
  exact (approx g_density g_is_bounded g_cont_p).sub (approx g_density g_is_bounded g_cont_q)

theorem smooth_no_ae_version (A : GaussianAnalyticity) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ h : V 2→ℝ,
      smoothOut s =ᵐ[(volume : Measure (V 2))]h → ¬ SchurConcave h := by
  filter_upwards [self_mem_nhdsWithin,smooth_gap_eventually] with s hs hgap
  intro h he
  have hs' : 0<s := hs
  have hA : AnalyticOnNhd ℝ (smoothOut s) univ :=
    conv_analytic A 2 (by norm_num) (by positivity) g_meas g_is_bounded
  exact strict_gap_no_ae_version (hA p (mem_univ p)).continuousAt
    (hA q (mem_univ q)).continuousAt hgap he

end BlockSums

#print axioms BlockSums.upper_coord
#print axioms BlockSums.lower_coord
#print axioms BlockSums.D_down
#print axioms BlockSums.f_schur
#print axioms BlockSums.coord_lower
#print axioms BlockSums.coord_upper
#print axioms BlockSums.coord_mem
#print axioms BlockSums.rect_volume
#print axioms BlockSums.rect_inter
#print axioms BlockSums.union_volume
#print axioms BlockSums.fiber_eq
#print axioms BlockSums.fiber_volume
#print axioms BlockSums.fiber_integral
#print axioms BlockSums.mat_det
#print axioms BlockSums.split4_preserving
#print axioms BlockSums.encode_preserving
#print axioms BlockSums.decode_preserving
#print axioms BlockSums.D_compact
#print axioms BlockSums.D_has_interior
#print axioms BlockSums.f_meas
#print axioms BlockSums.g_cont_at
#print axioms BlockSums.pair_sum_density_of_fibers
#print axioms BlockSums.pair_sum_density
#print axioms BlockSums.ca_map_volume
#print axioms BlockSums.h0_integral
#print axioms BlockSums.D_volume
#print axioms BlockSums.f_density
#print axioms BlockSums.g_density
#print axioms BlockSums.majorizes_T
#print axioms BlockSums.T_quasi
#print axioms BlockSums.gap_value
#print axioms BlockSums.no_version
#print axioms BlockSums.density_ae
#print axioms BlockSums.g_no_ae_version
#print axioms BlockSums.g_no_density_version
#print axioms BlockSums.blocks22
#print axioms BlockSums.geometric_counterexample
#print axioms BlockSums.conjecture_false
#print axioms BlockSums.density_conv
#print axioms BlockSums.conv_density
#print axioms BlockSums.conv_positive
#print axioms BlockSums.map_block_conv
#print axioms BlockSums.heat_density
#print axioms BlockSums.heat_factor
#print axioms BlockSums.heat_block
#print axioms BlockSums.square_majorization
#print axioms BlockSums.heat_schur
#print axioms BlockSums.conv_scaled
#print axioms BlockSums.approx
#print axioms BlockSums.conv_gaussian_expectation
#print axioms BlockSums.driver_input
#print axioms BlockSums.conv_analytic
#print axioms BlockSums.smooth_pair
#print axioms BlockSums.smooth_gap_eventually
#print axioms BlockSums.smooth_gap_limit
#print axioms BlockSums.smooth_no_ae_version
#print axioms BlockSums.analytic_eventually
#print axioms BlockSums.analytic_counterexample
