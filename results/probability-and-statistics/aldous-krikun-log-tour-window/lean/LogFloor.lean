import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Filter Topology
namespace AK
lemma log_floor_window {V : ℕ → ℝ} (hv : Tendsto V atTop atTop)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => ⌊b * Real.log (V n)⌋₊) atTop atTop ∧
    Tendsto (fun n => (⌊b * Real.log (V n)⌋₊ : ℝ) / Real.log (V n)) atTop (𝓝 b) ∧
    Tendsto (fun n => Real.log (V n) / (⌊b * Real.log (V n)⌋₊ : ℝ)) atTop (𝓝 (1/b)) := by
  have ht := Real.tendsto_log_atTop.comp hv
  have h : Tendsto (fun n => (⌊b * Real.log (V n)⌋₊ : ℝ) / Real.log (V n)) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp ht
  refine ⟨tendsto_nat_floor_atTop.comp (ht.const_mul_atTop hb), h, ?_⟩
  simpa only [one_div, inv_div] using h.inv₀ hb.ne'
end AK
