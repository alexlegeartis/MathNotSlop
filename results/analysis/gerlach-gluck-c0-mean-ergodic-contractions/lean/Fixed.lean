import Base
import Mathlib.Tactic.Abel
open Filter Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]
theorem mean_fixed {T : C0 𝕜 →L[𝕜] C0 𝕜} {x h : C0 𝕜}
    (hb : ∀ n : ℕ, ‖(T^n) x‖ ≤ ‖x‖)
    (hh : Tendsto (fun n => Avg T n x) atTop (𝓝 h)) : T h = h := by
  have ht : Tendsto (fun n => T (Avg T n x) - Avg T n x) atTop (𝓝 (T h - h)) :=
    ((T.continuous.tendsto h).comp hh).sub hh
  have he (n : ℕ) : T (Avg T n x) - Avg T n x = (n:𝕜)⁻¹ • ((T^n) x - x) := by
    unfold Avg
    rw [map_smul,map_sum]
    have HS : (∑ i ∈ range n, T ((T^i) x)) - (∑ i ∈ range n, (T^i) x) = (T^n) x - x := by
      rw [←sum_sub_distrib]
      have e (i : ℕ) : T ((T^i) x) = (T^(i+1)) x := by rw [pow_succ']; rfl
      simp_rw [e]
      rw [sum_range_sub (fun i => (T^i) x)]
      simp
    apply ZeroAtInftyContinuousMap.ext
    intro k
    change (n:𝕜)⁻¹ * (∑ i ∈ range n, T ((T^i) x)) k -
      (n:𝕜)⁻¹ * (∑ i ∈ range n, (T^i) x) k = (n:𝕜)⁻¹ * (((T^n) x - x) k)
    rw [←mul_sub]
    congr 1
    have H := congrArg (fun y : C0 𝕜 => y k) HS
    exact H
  have lim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (‖x‖+‖x‖)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (‖x‖+‖x‖)
  have hz : Tendsto (fun n => T (Avg T n x) - Avg T n x) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ lim
    intro n
    rw [he,norm_smul,norm_inv,RCLike.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb n) le_rfl)) (by positivity)
  exact sub_eq_zero.mp (tendsto_nhds_unique ht hz)
end GG
