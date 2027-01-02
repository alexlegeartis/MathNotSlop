import Lower
import Mathlib.Analysis.SpecialFunctions.Arsinh
namespace QHyp
open Set MeasureTheory Filter
open scoped Topology Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def deltaB (x : E) : ℝ := 1-‖x‖
noncomputable def tRatio (x y : E) : ℝ := ‖x-y‖/(2*min (deltaB x) (deltaB y))
noncomputable def jB (x y : E) : ℝ := Real.log (1+‖x-y‖/min (deltaB x) (deltaB y))
noncomputable def mB (x y : E) : ℝ := 2*Real.log (1+tRatio x y)
theorem deltaB_cont : Continuous (deltaB : E→ℝ) := continuous_const.sub continuous_norm
theorem deltaB_lip (a b : E) : deltaB a≤deltaB b+‖a-b‖ := by
  unfold deltaB
  have H := norm_sub_le a (a-b)
  rw [sub_sub_cancel] at H
  linarith
theorem deltaB_pos_iff (x : E) : 0<deltaB x ↔ ‖x‖<1 := by unfold deltaB; exact sub_pos
theorem ball_convex : Convex ℝ {x : E | 0<deltaB x} := by
  convert convex_ball (0:E) 1 using 1
  ext x
  simp [deltaB_pos_iff,Metric.mem_ball,dist_eq_norm]
noncomputable def ball_path {x y : E} (hx : 0<deltaB x) (hy : 0<deltaB y) :
    Path deltaB x y := segment ball_convex hx hy
theorem ball_min (x y : E) : min (deltaB x) (deltaB y)=1-max ‖x‖ ‖y‖ := by
  unfold deltaB; rcases le_total ‖x‖ ‖y‖ with H|H
  · rw [max_eq_right H,min_eq_right (by linarith)]
  · rw [max_eq_left H,min_eq_left (by linarith)]
theorem ball_lower {x y : E} (hx : 0<deltaB x) (hy : 0<deltaB y) :
    jB x y≤k deltaB x y := j_lower (ball_path hx hy) deltaB_cont deltaB_lip
theorem j_eq (x y : E) (hx : 0<deltaB x) (hy : 0<deltaB y) :
    jB x y=Real.log (1+2*tRatio x y) := by
  unfold jB tRatio
  congr 1
  have H := (lt_min hx hy).ne'
  field_simp [H]
theorem t_nonneg (x y : E) (hx : 0<deltaB x) (hy : 0<deltaB y) : 0≤tRatio x y := by
  unfold tRatio; positivity
theorem t_pos_iff {x y : E} (hx : 0<deltaB x) (hy : 0<deltaB y) :
    0<tRatio x y ↔ x≠y := by
  unfold tRatio
  rw [div_pos_iff_of_pos_right (by positivity),norm_pos_iff,sub_ne_zero]
theorem ball_bound {x y : E} (hx : 0<deltaB x) (hy : 0<deltaB y) :
    k deltaB x y≤‖x-y‖/min (deltaB x) (deltaB y) := by
  rw [norm_sub_rev]
  apply segment_cost_bound deltaB_cont ball_convex hx hy (lt_min hx hy)
  intro s hs
  have hx' : x∈Metric.closedBall (0:E) (max ‖x‖ ‖y‖) := by simp [Metric.mem_closedBall,dist_eq_norm,le_max_left]
  have hy' : y∈Metric.closedBall (0:E) (max ‖x‖ ‖y‖) := by simp [Metric.mem_closedBall,dist_eq_norm,le_max_right]
  have H := straight_mem (convex_closedBall (0:E) (max ‖x‖ ‖y‖)) hx' hy' hs
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero] at H
  rw [ball_min,deltaB]; linarith
end QHyp
