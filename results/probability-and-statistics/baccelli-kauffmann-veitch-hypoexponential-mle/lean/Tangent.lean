import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
open Filter Set Topology
namespace BKV

-- Restriction to segment from restricted optimum to unrestricted one.
theorem inward_positive {f : ℝ → ℝ} {d : ℝ}
    (hc : StrictConcaveOn ℝ (Icc (0:ℝ) 1) f)
    (hd : HasDerivWithinAt f d (Ioi 0) 0)
    (hu : f 0 ≤ f 1) : 0 < d := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs := hc.2 h0 h1 zero_ne_one (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hs
  have hp : 0 < slope f 0 (1/2) := by
    rw [slope_def_field]
    exact div_pos (by linarith) (by norm_num)
  refine hp.trans_le (le_of_tendsto_of_tendsto
    tendsto_const_nhds ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hd) ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t ht ht'
  change 0 < t at ht
  change t < 1/2 at ht'
  exact hc.concaveOn.antitoneOn_slope_gt h0 ⟨⟨ht.le,by linarith⟩,ht⟩
    ⟨⟨by norm_num,by norm_num⟩,by norm_num⟩ ht'.le

theorem boundary_nonpos {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Ioi 0) 0)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0) : d ≤ 0 := by
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hd)
  filter_upwards [hu, self_mem_nhdsWithin] with t h ht
  rw [slope_def_field,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (le_of_lt (show 0 < t from ht))
end BKV
