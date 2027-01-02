import Base
import Weights
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology
namespace Sofi

theorem normalize_summable {p : ℝ} (hp : 1 ≤ p) (x : ℕ → X)
    (hx : Summable (fun i => ‖x i‖ ^ p)) :
    ∃ B : ℝ, 0 < B ∧ (∀ i, ‖x i‖ / B ≤ 1) ∧
      Summable (fun i => (‖x i‖ / B) ^ p) ∧ (∑' i, (‖x i‖ / B) ^ p) ≤ 1 := by
  let S : ℝ := ∑' i, ‖x i‖ ^ p
  let B : ℝ := 1 + S
  have hS : 0 ≤ S := tsum_nonneg fun i => Real.rpow_nonneg (norm_nonneg _) _
  have hB : 1 ≤ B := by linarith
  have hBp : 0 < B := by linarith
  have H : S ≤ B ^ p := calc
    S ≤ B := by linarith
    _ = B ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ B ^ p := Real.rpow_le_rpow_of_exponent_le hB hp
  have ha (i : ℕ) : ‖x i‖ / B ≤ 1 := by
    rw [div_le_one₀ hBp]
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) hBp.le (by linarith : 0 < p)).mp
    exact (le_hasSum hx.hasSum i (fun j _ => Real.rpow_nonneg (norm_nonneg _) _)).trans H
  refine ⟨B,hBp,ha,?_,?_⟩
  · simp_rw [Real.div_rpow (norm_nonneg _) hBp.le]
    exact hx.div_const _
  · simp_rw [Real.div_rpow (norm_nonneg _) hBp.le]
    rw [tsum_div_const,div_le_one₀ (Real.rpow_pos_of_pos hBp p)]
    exact H

theorem larger_exponent {p s : ℝ} (hp : 1 ≤ p) (hps : p ≤ s) (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hs : Summable (fun i => a i ^ p))
    (ht : ∑' i, a i ^ p ≤ 1) :
    Summable (fun i => a i ^ s) ∧ (∑' i, a i ^ s) ≤ 1 := by
  have hle (i : ℕ) : a i ^ s ≤ a i ^ p :=
    Real.rpow_le_rpow_of_exponent_ge' (ha i).1 (ha i).2 (by linarith) hps
  have H := Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (ha i).1 _) hle hs
  exact ⟨H,(H.tsum_le_tsum hle hs).trans ht⟩

end Sofi
