import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
namespace DynamicalLang

/-- A one-step height bound suffices for the uniform canonical height comparison. -/
theorem normalized_height_lower (q : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (step : ∀ n, 4*q n-C ≤ q (n+1)) :
    ∀ n, q 0 - C/3 ≤ q n/(4:ℝ)^n := by
  have inv (n : ℕ) : (q 0 - C/3)*(4:ℝ)^n + C/3 ≤ q n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have h := step n
      linarith only [h,ih]
  intro n
  exact (le_div_iff₀ (pow_pos (by norm_num) _)).mpr (by linarith only [inv n,hC])

theorem naive_le_canonical (q : ℕ → ℝ) (C L : ℝ) (hC : 0 ≤ C)
    (step : ∀ n, 4*q n-C ≤ q (n+1))
    (lim : Tendsto (fun n => q n/(4:ℝ)^n) atTop (nhds L)) :
    q 0 ≤ L+C/3 := by
  have h := ge_of_tendsto lim (Filter.Eventually.of_forall (normalized_height_lower q C hC step))
  linarith only [h]

#print axioms naive_le_canonical
end DynamicalLang
