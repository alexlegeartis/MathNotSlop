import Range
namespace QHyp
open Set Filter
open scoped Topology
theorem sharp_limit {n : ℕ} (U : BallUpper n) (H : HalfFormula n) {t : ℝ} (ht : 0<t) :
    Tendsto (fun d => k deltaB (X n t d) (Y n t d)) (𝓝[>] (0:ℝ)) (𝓝 (2*Real.arsinh t)) := by
  let f := fun d => 2*Real.arsinh (ratioExt t d)
  have hc : ContinuousAt f 0 := continuousAt_const.mul (ratioExt_cont t).arsinh
  have hf : f 0=2*Real.arsinh t := by simp [f,ratioExt_zero]
  have hl : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (2*Real.arsinh t)) := by rw [←hf]; exact hc.continuousWithinAt
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), d<1/(1+t) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), 0<d := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hd,he] with d hd hD
    change 2*Real.arsinh (ratioExt t d)≤_
    rw [←ratioExt_eq ht hd hD]
    exact sharp_half H ht hd hD
  · filter_upwards [hd,he] with d hd hD
    obtain ⟨hx,hy,hr⟩ := sharp_data n ht hd hD
    have hne := (t_pos_iff hx hy).mp (hr.symm ▸ ht)
    exact (by simpa [hr] using (upper U hx hy hne).le)
end QHyp
