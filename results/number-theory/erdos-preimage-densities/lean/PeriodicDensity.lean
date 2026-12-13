import PeriodicCount
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity

theorem periodic_density (v : ℕ → ℕ) {T : ℕ} (hT : 0 < T)
    (hper : ∀ i, v (i+T) = v i) (hb : ∀ i, v i ≤ 1) :
    Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range n, v i : ℕ) : ℝ) / n) atTop
      (𝓝 (((∑ i ∈ Finset.range T, v i : ℕ) : ℝ) / T)) := by
  let S : ℕ := ∑ i ∈ Finset.range T, v i
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have hs : S ≤ T := by
    have H (r : ℕ) : (∑ i ∈ Finset.range r, v i) ≤ r := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ]
        have hv := hb r
        omega
    exact H T
  have hst : (S : ℝ) ≤ T := by exact_mod_cast hs
  have hsn : (0 : ℝ) ≤ S := by positivity
  let a : ℕ → ℝ := fun n => ((∑ i ∈ Finset.range n, v i : ℕ) : ℝ)
  change Tendsto (fun n : ℕ => a n / n) atTop (𝓝 ((S : ℝ)/T))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hl : Tendsto (fun n : ℕ => (T : ℝ) / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hlow,hhigh⟩ := periodic_count_window v hT hper hb n
  have h₁ : ((n/T : ℕ) : ℝ)*(S : ℝ) ≤ a n := by
    dsimp [a,S] at *
    exact_mod_cast hlow
  have h₂ : a n ≤ ((n/T : ℕ) : ℝ)*(S : ℝ) + T := by
    dsimp [a,S] at *
    exact_mod_cast hhigh
  have hq : (n : ℝ) = ((n/T : ℕ) : ℝ)*T + (n%T : ℕ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm T] using (Nat.div_add_mod n T).symm : n = n/T*T + n%T)
  have hr : ((n%T : ℕ) : ℝ) ≤ T := by exact_mod_cast (Nat.mod_lt n hT).le
  have hr₀ : (0:ℝ) ≤ (n%T : ℕ) := by positivity
  have hp₁ := mul_le_mul_of_nonneg_right h₁ ht.le
  have hp₂ := mul_le_mul_of_nonneg_right h₂ ht.le
  have hk := mul_nonneg hr₀ hsn
  have hm := mul_le_mul hr hst hsn ht.le
  have hTN : 0 < (T : ℝ)*n := mul_pos ht hp
  rw [Real.dist_eq, abs_le]
  constructor
  · have H : (S : ℝ)*n - (T:ℝ)^2 ≤ a n*T := by rw [hq]; nlinarith only [hp₁, hm]
    apply (le_of_mul_le_mul_right ?_ hTN)
    field_simp
    nlinarith only [H]
  · have H : a n*T ≤ (S : ℝ)*n + (T:ℝ)^2 := by rw [hq]; nlinarith only [hp₂,hk]
    apply (le_of_mul_le_mul_right ?_ hTN)
    field_simp
    nlinarith only [H]
#print axioms periodic_density
end ErdosMultiplicity
