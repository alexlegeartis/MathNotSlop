import DiskBound
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set Metric
open scoped ComplexConjugate
namespace BK
noncomputable section
def involDisk (w z : ℂ) := (w-z)/(1-conj w*z)
lemma norm_involDisk (w z : ℂ) : ‖involDisk w z‖ = pseudo z w := by
  rw [involDisk,norm_div,norm_sub_rev,pseudo]
lemma invol_maps {w : ℂ} (hw : inDisk w) :
    MapsTo (involDisk w) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff,norm_involDisk]
  exact pseudo_lt_one (mem_ball_zero_iff.mp hz) hw
lemma invol_diff {w : ℂ} (hw : inDisk w) :
    DifferentiableOn ℂ (involDisk w) (ball 0 1) := by
  unfold involDisk
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) ?_
  intro z hz
  exact norm_pos_iff.mp (denom_pos (mem_ball_zero_iff.mp hz) hw)
lemma invol_twice {w z : ℂ} (hw : inDisk w) (hz : inDisk z) :
    involDisk w (involDisk w z) = z := by
  have h₁ := norm_pos_iff.mp (denom_pos hz hw)
  have ha : inDisk (involDisk w z) := mem_ball_zero_iff.mp (invol_maps hw (mem_ball_zero_iff.mpr hz))
  have h₂ := norm_pos_iff.mp (denom_pos ha hw)
  rw [involDisk,div_eq_iff h₂]
  let d : ℂ := 1-conj w*z
  have hd : d ≠ 0 := h₁
  change w-(w-z)/d = z*(1-conj w*((w-z)/d))
  field_simp [hd]
  dsimp [d]
  ring

lemma disk_pick {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : inDisk z) (hw : inDisk w) :
    pseudo (f z) (f w) ≤ pseudo z w := by
  have hw' : inDisk (f w) := mem_ball_zero_iff.mp (hf (mem_ball_zero_iff.mpr hw))
  let g := involDisk (f w) ∘ f ∘ involDisk w
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    (invol_diff hw').comp (hd.comp (invol_diff hw) (invol_maps hw)) (hf.comp (invol_maps hw))
  have hm : MapsTo g (ball 0 1) (closedBall 0 1) :=
    ((invol_maps hw').comp (hf.comp (invol_maps hw))).mono_right ball_subset_closedBall
  have h0 : g 0 = 0 := by simp [g,involDisk]
  have ha : ‖involDisk w z‖ < 1 := by rw [norm_involDisk]; exact pseudo_lt_one hz hw
  have H := Complex.norm_le_norm_of_mapsTo_ball hg hm h0 ha
  simpa only [g,Function.comp_apply,invol_twice hw hz,norm_involDisk] using H
end
end BK
