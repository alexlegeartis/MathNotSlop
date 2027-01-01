import Model
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Matrix
open Matrix Filter Topology Finset
open scoped Matrix
namespace Tridiag
variable {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℝ}
theorem norm_le_three (hx : ∀ i j, 0 ≤ X i j) (hb : ∀ i j, X i j ≤ 3 * Y i j)
    (y : Fin N → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ‖X *ᵥ y‖ ≤ 3 * ‖Y *ᵥ y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hn : 0 ≤ (X *ᵥ y) i := by
    simp only [Matrix.mulVec,dotProduct]
    exact sum_nonneg fun j _ => mul_nonneg (hx i j) (hy j)
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  have hv : (Y *ᵥ y) i ≤ ‖Y *ᵥ y‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Y *ᵥ y) i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3))
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb i j) (hy j)

theorem positive_rhs {c : ℝ} (z : Fin N)
    (h : c * ‖fun i => Y i z‖ < ‖fun i => X i z‖) :
    ∃ y : Fin N → ℝ, (∀ i, 0 < y i) ∧ c * ‖Y *ᵥ y‖ < ‖X *ᵥ y‖ := by
  let y (t : ℝ) (i : Fin N) := (if i=z then (1:ℝ) else 0)+t
  have hc (A : Matrix (Fin N) (Fin N) ℝ) : Continuous (fun t => ‖A *ᵥ y t‖) := by
    apply Continuous.norm
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct,y]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.add continuous_id)
  have he (A : Matrix (Fin N) (Fin N) ℝ) : A *ᵥ y 0 = fun i => A i z := by
    funext i
    simp [Matrix.mulVec,dotProduct,y,mul_ite]
  have hh : c * ‖Y *ᵥ y 0‖ < ‖X *ᵥ y 0‖ := by rw [he,he]; exact h
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), c * ‖Y *ᵥ y t‖ < ‖X *ᵥ y t‖ :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), c * ‖Y *ᵥ y t‖ < ‖X *ᵥ y t‖ from
      (continuous_const.mul (hc Y)).continuousAt.eventually_lt (hc X).continuousAt hh).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨t,ht,hp⟩ := (ev.and self_mem_nhdsWithin).exists
  refine ⟨y t,fun i => ?_,ht⟩
  have hpos : 0<t := hp
  unfold y; split_ifs <;> linarith
end Tridiag
