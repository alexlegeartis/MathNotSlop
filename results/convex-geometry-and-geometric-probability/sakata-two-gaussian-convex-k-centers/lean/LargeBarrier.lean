import LargeSign
import Mathlib.Analysis.Convex.Deriv
namespace Sakata
open Real Set Filter
open scoped Topology
lemma largeBarrier : ∃ r ∈ Ioo (0:ℝ) 1, ∃ γ : ℝ, 0 < γ ∧
    StrictMonoOn (L (1/4)) (Icc 0 r) ∧
    ConvexOn ℝ (Icc 0 r) (fun s => L (1/4) s - γ/2*s^2) := by
  let γ := L2 0 / 2
  have hγ : 0 < γ := half_pos largeSigns.2
  have hc : Continuous L2 := by
    have j : Continuous J := continuous_iff_continuousAt.mpr fun x => (dJ x).continuousAt
    unfold L2
    exact ((j.neg.div_const 2).add hcH).add
      (Continuous.mul (by fun_prop) (hcH.comp (continuous_id.sub continuous_const)))
  have hn : ∀ᶠ x in 𝓝 (0:ℝ), 0 < L1 x ∧ γ < L2 x :=
    ((dL1 0).continuousAt.eventually (lt_mem_nhds largeSigns.1)).and
      (hc.continuousAt.eventually (lt_mem_nhds (show γ < L2 0 from half_lt_self largeSigns.2)))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hn
  let r := min (δ/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have good : ∀ x ∈ Icc 0 r, 0 < L1 x ∧ γ < L2 x := by
    intro x hx
    apply hd
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  refine ⟨r,⟨hr,(min_le_right _ _).trans_lt (by norm_num)⟩,γ,hγ,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun x => (dL x).continuousAt).continuousOn
    intro x hx
    rw [(dL x).deriv]
    exact (good x (interior_subset hx)).1
  · let F := fun s : ℝ => L (1/4) s - γ/2*s^2
    have df (x : ℝ) : HasDerivAt F (L1 x - γ*x) x := by
      unfold F
      convert! (dL x).sub (((hasDerivAt_id' x).pow 2).const_mul (γ/2)) using 1 <;> try rfl
      all_goals simp <;> ring
    have ddf (x : ℝ) : HasDerivAt (deriv F) (L2 x - γ) x := by
      rw [show deriv F = (fun y => L1 y - γ*y) from funext fun y => (df y).deriv]
      simpa using! (dL1 x).sub ((hasDerivAt_id' x).const_mul γ)
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _) (f:=F)
    · exact fun x _ => (df x).differentiableAt.differentiableWithinAt
    · exact fun x _ => (ddf x).differentiableAt.differentiableWithinAt
    intro x hx
    change 0 ≤ deriv (deriv F) x
    rw [(ddf x).deriv]
    exact sub_nonneg.mpr (good x hx).2.le
end Sakata
