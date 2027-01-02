import Core
open Set MeasureTheory
open scoped Interval
namespace QHyp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {δ : E → ℝ} {x y : E} (p : Path δ x y) {s : ℝ} (hs : s ∈ Icc 0 p.T)
include hs in
theorem split_cost (hc : Continuous δ) :
    k δ x (p.γ s) + k δ (p.γ s) y ≤ cost p := by
  let u : Path δ x (p.γ s) :=
    { T := s, γ := p.γ, hT := hs.1, start := p.start, finish := rfl,
      lip := p.lip.mono (Icc_subset_Icc le_rfl hs.2)
      inside := fun t ht => p.inside t ⟨ht.1,ht.2.trans hs.2⟩ }
  have sub : ∀ t ∈ Icc 0 (p.T-s), t+s ∈ Icc 0 p.T := by
    rintro t ⟨l,r⟩; constructor <;> linarith [hs.1]
  let v : Path δ (p.γ s) y :=
    { T := p.T-s, γ := fun t => p.γ (t+s), hT := sub_nonneg.mpr hs.2
      start := by simp
      finish := by simp [p.finish]
      lip := by
        apply LipschitzOnWith.of_dist_le_mul
        intro a ha b hb
        simpa only [dist_add_right] using p.lip.dist_le_mul _ (sub a ha) _ (sub b hb)
      inside := fun t ht => p.inside _ (sub t ht) }
  let f := fun t => (δ (p.γ t))⁻¹
  have H := cost_integrable p hc
  have A : IntervalIntegrable f volume 0 s := H.mono_set (by
    rw [uIcc_of_le hs.1,uIcc_of_le p.hT]; exact Icc_subset_Icc le_rfl hs.2)
  have B : IntervalIntegrable f volume s p.T := H.mono_set (by
    rw [uIcc_of_le hs.2,uIcc_of_le p.hT]; exact Icc_subset_Icc hs.1 le_rfl)
  apply (add_le_add (k_le u) (k_le v)).trans
  have hv : cost v = ∫ t in s..p.T, f t := by
    change (∫ t in 0..p.T-s, f (t+s)) = _
    rw [intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel]
  rw [hv]
  exact (intervalIntegral.integral_add_adjacent_intervals A B).le
end QHyp
