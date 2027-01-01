import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Filter Topology Asymptotics
namespace Stevic
lemma stable_weight {e w : ℕ → ℝ} {a C : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hw : ∀ᶠ n in atTop, 0 < w n)
    (hr : Tendsto (fun n => w (n+1)/w n) atTop (𝓝 1))
    (he : ∀ᶠ n in atTop, |e (n+1)| ≤ a*|e n| + C*w n) :
    IsBigO atTop e w := by
  let b := (a+1)/2
  have hb : a < b := by unfold b; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hw.and he).and (hr.eventually (lt_mem_nhds (show b < 1 by unfold b; linarith))))
  let D := max (|e N| / w N) (C/(b-a))
  have p := (hN N le_rfl).1.1
  have d0 : 0 ≤ D := le_trans (div_nonneg (abs_nonneg _) p.le) (le_max_left _ _)
  have dC : C ≤ D*(b-a) := (div_le_iff₀ (sub_pos.mpr hb)).mp (le_max_right _ _)
  refine IsBigO.of_bound D (eventually_atTop.2 ⟨N,?_⟩)
  intro n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hN n hn).1.1]
  induction n, hn using Nat.le_induction with
  | base => exact (div_le_iff₀ p).mp (le_max_left _ _)
  | succ k hk ih =>
    obtain ⟨⟨pw,step⟩,ratio⟩ := hN k hk
    have low := (lt_div_iff₀ pw).mp (show b < w (k+1)/w k from ratio)
    exact step.trans (by
      linarith only [mul_le_mul_of_nonneg_left ih ha,
        mul_le_mul_of_nonneg_right dC pw.le, mul_le_mul_of_nonneg_left low.le d0])
end Stevic
