import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
open Filter Topology
namespace AK
lemma identify_open_threshold (p : ℝ → ℕ → ℝ) {c μ : ℝ} (hc : 0 < c) (hm : 0 < μ)
    (a0 : ∀ a, 0 < a → a < c → Tendsto (p a) atTop (𝓝 0))
    (a1 : ∀ a, c < a → Tendsto (p a) atTop (𝓝 1))
    (v0 : ∀ a, 0 < a → a * μ < 1 → Tendsto (p a) atTop (𝓝 0))
    (v1 : ∀ a, 0 < a → 1 < a * μ → Tendsto (p a) atTop (𝓝 1)) :
    μ = 1/c := by
  have he : c = 1/μ := by
    rcases lt_trichotomy c (1/μ) with h|h|h
    · obtain ⟨a,ha,hb⟩ := exists_between h
      exact False.elim (zero_ne_one (tendsto_nhds_unique
        (v0 a (hc.trans ha) ((lt_div_iff₀ hm).mp hb)) (a1 a ha)))
    · exact h
    · obtain ⟨a,ha,hb⟩ := exists_between h
      have hp := (one_div_pos.mpr hm).trans ha
      exact False.elim (zero_ne_one (tendsto_nhds_unique
        (a0 a hp hb) (v1 a hp ((div_lt_iff₀ hm).mp ha))))
  simp only [he,one_div,inv_inv]
end AK
