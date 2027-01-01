import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Filter
open scoped Topology InnerProductSpace
namespace DiskEscape
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
lemma dense_scalar {S : Set E} (hd : Dense S) (f : ℕ → E → ℂ) (C : ℝ) (hc : 0 ≤ C)
    (hl : ∀ n x y, ‖f n x - f n y‖ ≤ C * ‖x-y‖)
    (ht : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => f n x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨y,hy,hs⟩ := Metric.dense_iff.mp hd x (ε/2/(C+1)) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  have hxy := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hy
  filter_upwards [Metric.tendsto_nhds.mp (ht y hs) (ε/2) (by positivity)] with n hn
  have H := dist_triangle (f n x) (f n y) 0
  rw [dist_eq_norm (f n x) (f n y)] at H
  nlinarith only [H,hn,hl n x y,hxy,norm_nonneg (x-y)]

lemma weak_of_dense {S : Set E} (hd : Dense S) (T : ℕ → E →L[ℂ] E)
    {C : ℝ} (hb : ∀ n, ‖T n‖ ≤ C)
    (ht : ∀ x ∈ S, ∀ y ∈ S, Tendsto (fun n => inner ℂ (T n x) y) atTop (𝓝 0))
    (x y : E) : Tendsto (fun n => inner ℂ (T n x) y) atTop (𝓝 0) := by
  have hc := (norm_nonneg _).trans (hb 0)
  refine dense_scalar hd (fun n z => inner ℂ (T n z) y) (C * ‖y‖) (by positivity) ?_ ?_ x
  · intro n u v
    rw [← inner_sub_left, ← map_sub]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_right_comm C ‖y‖]
    exact mul_le_mul_of_nonneg_right ((T n).le_of_opNorm_le (hb n) _) (norm_nonneg _)
  · intro z hz
    refine dense_scalar hd (fun n w => inner ℂ (T n z) w) (C * ‖z‖) (by positivity) ?_ (ht z hz) y
    intro n u v
    rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((T n).le_of_opNorm_le (hb n) _) (norm_nonneg _))
end DiskEscape
