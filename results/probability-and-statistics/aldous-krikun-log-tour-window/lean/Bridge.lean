import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
open Filter Topology
namespace AK
variable {P F err k : ℕ → ℝ} {a b : ℝ}

lemma scaled_lower_one (hk : Tendsto k atTop (𝓝 1)) (hba : b < a)
    (he : Tendsto err atTop (𝓝 0)) (hf : Tendsto F atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, P n ≤ 1 ∧ (b ≤ k n * a → F n ≤ P n + err n)) :
    Tendsto P atTop (𝓝 1) := by
  have H := hf.sub he
  rw [sub_zero] at H
  have K := hk.mul_const a
  rw [one_mul] at K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds ?_
    (h.mono fun _ hh => hh.1)
  filter_upwards [h,K.eventually_const_lt hba] with n hn hkn
  exact sub_le_iff_le_add.mpr (hn.2 hkn.le)

lemma scaled_upper_zero (hk : Tendsto k atTop (𝓝 1)) (hab : a < b)
    (he : Tendsto err atTop (𝓝 0)) (hf : Tendsto F atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 ≤ P n ∧ (k n * a ≤ b → P n ≤ F n + err n)) :
    Tendsto P atTop (𝓝 0) := by
  have H := hf.add he
  rw [add_zero] at H
  have K := hk.mul_const a
  rw [one_mul] at K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (h.mono fun _ hh => hh.1) ?_
  filter_upwards [h,K.eventually_lt_const hab] with n hn hkn
  exact hn.2 hkn.le
end AK
