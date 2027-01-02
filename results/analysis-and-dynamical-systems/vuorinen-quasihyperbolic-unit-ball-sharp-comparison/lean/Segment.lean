import Core
import Mathlib.Analysis.Normed.Module.Convex
namespace QHyp
open Set MeasureTheory Filter
open scoped Topology Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def straight (x y : E) (s : ℝ) : E :=
  x+(s/‖y-x‖) • (y-x)
theorem straight_start (x y : E) : straight x y 0=x := by simp [straight]
theorem straight_finish (x y : E) : straight x y ‖y-x‖=y := by
  by_cases H : y=x
  · simp [straight,H]
  · have H' : ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr H)
    simp [straight,H',add_comm x]
theorem straight_lip (x y : E) : LipschitzWith 1 (straight x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  by_cases H : y=x
  · simp [straight,H]
  · have H' : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr H)
    rw [dist_eq_norm,show straight x y s-straight x y t = ((s-t)/‖y-x‖) • (y-x) by
      unfold straight
      rw [sub_div,sub_smul]; abel]
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos H',div_mul_cancel₀ _ H'.ne',Real.dist_eq]
    norm_num
theorem straight_mem {D : Set E} (hD : Convex ℝ D) {x y : E} (hx:x∈D) (hy:y∈D)
    {s : ℝ} (hs : s∈Icc 0 ‖y-x‖) : straight x y s∈D := by
  by_cases H : y=x
  · simpa [straight,H] using hx
  · have H' : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr H)
    have hq : 0≤s/‖y-x‖ := div_nonneg hs.1 H'.le
    have hr : s/‖y-x‖≤1 := (div_le_one H').mpr hs.2
    have H := hD hx hy (show 0≤1-s/‖y-x‖ by linarith) hq (by ring)
    rw [show straight x y s=(1-s/‖y-x‖) • x+(s/‖y-x‖) • y by
      unfold straight; rw [smul_sub,sub_smul,one_smul]; abel]
    exact H
noncomputable def segment {δ : E→ℝ} {x y : E} (hD : Convex ℝ {z | 0<δ z})
    (hx : 0<δ x) (hy : 0<δ y) : Path δ x y where
  T := ‖y-x‖
  γ := straight x y
  hT := norm_nonneg _
  start := straight_start x y
  finish := straight_finish x y
  lip := (straight_lip x y).lipschitzOnWith
  inside := fun _ hs => straight_mem hD hx hy hs
theorem segment_cost_bound {δ : E→ℝ} {x y : E} (hc : Continuous δ)
    (hD : Convex ℝ {z | 0<δ z}) (hx : 0<δ x) (hy : 0<δ y) {b : ℝ} (hb : 0<b)
    (h : ∀ s∈Icc 0 ‖y-x‖, b≤δ (straight x y s)) :
    k δ x y≤‖y-x‖/b := by
  apply (k_le (segment hD hx hy)).trans
  unfold cost
  change (∫ s in 0..‖y-x‖, (δ (straight x y s))⁻¹) ≤ _
  calc
    _ ≤ ∫ _ in 0..‖y-x‖, b⁻¹ := intervalIntegral.integral_mono_on (norm_nonneg _)
      (cost_integrable (segment hD hx hy) hc) intervalIntegrable_const
      (fun s hs => (inv_le_inv₀ ((segment hD hx hy).inside s hs) hb).mpr (h s hs))
    _ = _ := by simp [intervalIntegral.integral_const,div_eq_mul_inv]
end QHyp
