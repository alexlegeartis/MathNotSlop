import Euclid
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace QHyp
open Set Metric
variable {n : ℕ}
theorem exact_half {x : V n} (hx : 0 < deltaH x) :
    infDist x (frontier {z : V n | z 0 < 1}) = deltaH x := by
  have eq : frontier {z : V n | z 0 < 1} = {z : V n | z 0 = 1} := by
    have H := (PiLp.isOpenMap_apply 2 (fun _ : Fin (n+2) => ℝ) 0).preimage_frontier_eq_frontier_preimage
      (PiLp.continuous_apply 2 (fun _ : Fin (n+2) => ℝ) 0) (Iio 1)
    rw [frontier_Iio] at H
    exact H.symm
  rw [eq]
  let y := x + v2 n (deltaH x) 0
  have hy : y ∈ {z : V n | z 0 = 1} := by
    change y 0 = 1
    simp [y,deltaH]
  apply le_antisymm
  · apply (infDist_le_dist_of_mem hy (x := x)).trans
    rw [dist_comm,dist_eq_norm,show y-x = v2 n (deltaH x) 0 by simp [y]]
    nlinarith [v2_norm_sq n (deltaH x) 0]
  · apply (le_infDist ⟨y,hy⟩).mpr
    intro z hz
    change z 0 = 1 at hz
    rw [dist_comm,dist_eq_norm]
    simpa [PiLp.sub_apply,hz,deltaH] using coord_le_norm (z-x) 0

theorem exact_ball {x : V n} (hx : 0 < deltaB x) :
    infDist x (frontier (ball (0 : V n) 1)) = deltaB x := by
  rw [frontier_ball _ one_ne_zero]
  have ex : ∃ y : V n, ‖y‖ = 1 ∧ dist x y = 1-‖x‖ := by
    by_cases e : x = 0
    · subst x
      have h : ‖v2 n 1 0‖ = 1 := by nlinarith [v2_norm_sq n 1 0,norm_nonneg (v2 n 1 0)]
      exact ⟨_,h,by simp [h]⟩
    have p := norm_pos_iff.mpr e
    refine ⟨‖x‖⁻¹ • x,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
    · rw [dist_comm,dist_eq_norm,show ‖x‖⁻¹ • x-x=(‖x‖⁻¹-1) • x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
      have l : 1 < ‖x‖⁻¹ := by rw [← one_div,lt_div_iff₀ p,one_mul]; exact sub_pos.mp hx
      rw [abs_of_pos (sub_pos.mpr l),sub_mul,inv_mul_cancel₀ p.ne',one_mul]
  obtain ⟨y,hy,ey⟩ := ex
  have m : y ∈ sphere (0 : V n) 1 := by simpa [mem_sphere] using hy
  apply le_antisymm ((infDist_le_dist_of_mem m (x := x)).trans_eq ey)
  apply (le_infDist ⟨y,m⟩).mpr
  intro z hz
  have h : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  rw [dist_comm,dist_eq_norm]
  simpa [deltaB,h] using norm_sub_norm_le z x
end QHyp
