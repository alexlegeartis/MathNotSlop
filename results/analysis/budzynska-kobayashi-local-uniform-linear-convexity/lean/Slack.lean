import HolDisk
import Mathlib.Analysis.Complex.AbsMax
open Set Metric
namespace BK
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma circle_slack {f g : ℂ → X} (hf : DiskMap f) (hg : DiskMap g)
    {r s d δ : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s < 1)
    (hd : d ≤ ‖f (↑r) - g (↑r)‖)
    (hmod : ∀ u v : X, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → d ≤ ‖u-v‖ → ‖mid u v‖ ≤ 1-δ) :
    ∃ ξ : ℂ, ‖ξ‖ = s ∧ ‖mid (f ξ) (g ξ)‖ ≤ 1-δ := by
  have hsp := hr.trans_lt hrs
  have hsub : closedBall (0:ℂ) s ⊆ B ℂ := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    exact mem_B.mpr (hw.trans_lt hs)
  have hc : DiffContOnCl ℂ (fun ζ => f ζ - g ζ) (ball (0:ℂ) s) :=
    (hf.1.sub hg.1).diffContOnCl_ball hsub
  obtain ⟨ξ,hξ,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨0,mem_ball_self hsp⟩ hc
  rw [frontier_ball (0:ℂ) (ne_of_gt hsp),mem_sphere_zero_iff_norm] at hξ
  have hξB : ξ ∈ B ℂ := mem_B.mpr (hξ.trans_lt hs)
  have hrc : (↑r:ℂ) ∈ closure (ball (0:ℂ) s) := subset_closure (mem_ball_zero_iff.mpr (by simpa [abs_of_nonneg hr] using hrs))
  have hsep : d ≤ ‖f ξ-g ξ‖ := hd.trans (hm hrc)
  exact ⟨ξ,hξ,hmod _ _ (mem_B.mp (hf.2 hξB)).le (mem_B.mp (hg.2 hξB)).le hsep⟩

lemma slack_distance (hD : DTV X) {z u : X} (hz : z ∈ B X) (hu : u ∈ B X)
    {R₁ δ : ℝ} (hR : kob 0 z ≤ R₁) (hδ : 0 < δ) (hδ' : δ < 1) (h : ‖u‖ ≤ 1-δ) :
    kob z u ≤ R₁+Real.artanh (1-δ) := by
  have h₁ := kob_triangle hD hz zero_B hu
  rw [kob_symm z 0,radial hD hu] at h₁
  exact h₁.trans (add_le_add hR (Real.artanh_le_artanh (by linarith [norm_nonneg u]) (by linarith) h))

#print axioms circle_slack
#print axioms slack_distance
end
end BK
