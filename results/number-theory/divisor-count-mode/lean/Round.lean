import Mathlib.Data.Real.Basic
import Mathlib.Tactic
lemma interiorRound {m k : ℕ} {a x δ : ℝ} (ha : δ < a) (hb : a < 1-δ)
    (hx : |x - (m+a)| ≤ δ/2) (hk : k ≤ x+δ/2) (hl : x-δ/2 ≤ (k:ℝ)+1) : k = m := by
  obtain ⟨hlx,hux⟩ := abs_le.mp hx
  have up : (k : ℝ) < (m:ℝ)+1 := by linarith
  have dn : (m : ℝ) < (k:ℝ)+1 := by linarith
  have h1 : k < m+1 := by exact_mod_cast up
  have h2 : m < k+1 := by exact_mod_cast dn
  omega
