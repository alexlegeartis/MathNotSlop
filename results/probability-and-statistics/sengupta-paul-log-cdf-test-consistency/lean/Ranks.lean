import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
open Filter Topology
namespace Tent
theorem rank_fraction {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => ⌊r * (n:ℝ)⌋₊) atTop atTop ∧
    Tendsto (fun n : ℕ => (⌊r * (n:ℝ)⌋₊ : ℝ) / n) atTop (𝓝 r) :=
  ⟨tendsto_nat_floor_mul_atTop r hr,
    (tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop⟩
theorem chord_mono {a b c x y z : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ≤ a) (hy : b ≤ y) (hz : z ≤ c) (hyz : y < z) :
    (b-a)/(c-a) ≤ (y-x)/(z-x) := by
  apply (div_le_div_iff₀ (by linarith : 0 < c-a) (by linarith : 0 < z-x)).mpr
  linarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hz),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hbc.le),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (hab.trans hbc).le)]
end Tent
