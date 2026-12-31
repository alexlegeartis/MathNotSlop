import Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
namespace Baz
open Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma jet_support_coordinate {d : ℝ} {A : WB E d} {H : E → ℝ}
    (h : Represents A H) {u p : E} (hp : Maximizes A.K u p)
    (w : E) (b c : ℝ)
    (jet : ∀ᶠ t : ℝ in 𝓝 0, H (u + t • w) = H u + b*t + c*t*t) :
    ⟪p,w⟫_ℝ = b := by
  let a := b - ⟪p,w⟫_ℝ
  have hm : ∀ᶠ t : ℝ in 𝓝 0, 0≤a*t+c*t*t := by
    filter_upwards [jet] with t ht
    have le := support_lower h (u + t • w) hp.1
    rw [ht, support_eq_of_max h hp, inner_add_right, real_inner_smul_right] at le
    unfold a
    linarith
  have he : a=0 := by
    by_contra ha
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hm
    let s := min (r/2) (|a|/(2*(|c|+1)))
    have hs : 0<s := lt_min (by positivity) (div_pos (abs_pos.mpr ha) (by positivity))
    have hsr : s<r := (min_le_left _ _).trans_lt (by linarith)
    have hsa : s≤|a|/(2*(|c|+1)) := min_le_right _ _
    have hsa' := (le_div_iff₀ (show 0<2*(|c|+1) by positivity)).mp hsa
    have hc : |c| * s≤|a|/2 := by nlinarith
    have hc' : c*s≤|a|/2 := (mul_le_mul_of_nonneg_right (le_abs_self c) hs.le).trans hc
    have hc'' := mul_le_mul_of_nonneg_right hc' hs.le
    have has : 0 < |a| * s := mul_pos (abs_pos.mpr ha) hs
    rcases lt_or_gt_of_ne ha with han|hap
    · have hmem : s∈Metric.ball (0:ℝ) r := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]; exact hsr
      have hh := hball hmem
      change 0≤a*s+c*s*s at hh
      rw [abs_of_neg han] at hc'' has
      nlinarith
    · have hmem : -s∈Metric.ball (0:ℝ) r := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos hs]; exact hsr
      have hh := hball hmem
      change 0≤a*(-s)+c*(-s)*(-s) at hh
      rw [abs_of_pos hap] at hc'' has
      nlinarith
  exact (sub_eq_zero.mp he).symm

end Baz
