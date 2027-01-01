import Base
open Filter Topology
namespace Greenspan
theorem origin_bound {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    {p : X} {F : X → Y} {r : X → ℝ} (C : ℝ)
    (hr : ContinuousAt r p) (hz : r p = 0)
    (h : ∀ q, ‖F q‖ ≤ C * r q) : ContinuousAt F p := by
  have hf : F p = 0 := norm_le_zero_iff.mp (by simpa [hz] using h p)
  rw [ContinuousAt, hf, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun q => C * r q) (𝓝 p) (𝓝 0) := by
    simpa [hz] using (show ContinuousAt (fun q => C * r q) p from
      continuousAt_const.mul hr).tendsto
  exact squeeze_zero (fun q => norm_nonneg _) h hlim

theorem inv_scale_bound {s k m : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hm : 0 < m) (hk : m ≤ k) :
    0 < 1-s+s*k ∧ |(1-s+s*k)⁻¹| ≤ (min 1 m)⁻¹ := by
  have hp : 0 < min 1 m := lt_min one_pos hm
  have h : min 1 m ≤ 1-s+s*k := by
    have H := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) m) (sub_nonneg.mpr hs')
    have J := mul_le_mul_of_nonneg_left ((min_le_right (1:ℝ) m).trans hk) hs
    linarith
  have ht := hp.trans_le h
  exact ⟨ht,by rw [abs_of_pos (inv_pos.mpr ht)]; simpa only [one_div] using one_div_le_one_div_of_le hp h⟩
end Greenspan
