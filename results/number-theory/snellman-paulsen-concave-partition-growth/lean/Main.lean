import Lower
import Upper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter
open scoped Topology
namespace SP
noncomputable section

/-- Sharp order for the actual number of concave partitions of n,
using the two explicit established lattice-encoding/counting results. -/
theorem sharp_growth (c : ChainPrior) (b : BaryPrior) :
    ∃ c₀ C : ℝ, 0<c₀ ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
      c₀*((n:ℝ)^(1/3:ℝ)*Real.log n^(2/3:ℝ)) ≤ Real.log (pc n) ∧
      Real.log (pc n) ≤ C*((n:ℝ)^(1/3:ℝ)*Real.log n^(2/3:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := b
  refine ⟨1/1280000,1008+C*7^(2/3:ℝ)*3^(1/3:ℝ),by norm_num,by positivity,?_⟩
  filter_upwards [lower_log c,eventually_ge_atTop (4:ℕ)] with n hl hn
  refine ⟨by linarith,(upper_log c hC hb n).trans (SPScale.upper hn C hC.le)⟩

/-- The order originally conjectured by Snellman–Paulsen is too small.
This does not require the Bárány–Pach upper bound. -/
theorem conjecture_false (c : ChainPrior) :
    Tendsto (fun n : ℕ=>Real.log (pc n)/(n:ℝ)^(1/3:ℝ)) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp hlog
  have hlow : Tendsto (fun n : ℕ=>(Real.log (n:ℝ))^(2/3:ℝ)/1280000) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) hp
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [lower_log c,eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hpos : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
  apply (le_div_iff₀ hpos).mpr
  linarith [show Real.log (n:ℝ)^(2/3:ℝ)/1280000*(n:ℝ)^(1/3:ℝ) =
    ((n:ℝ)^(1/3:ℝ)*Real.log (n:ℝ)^(2/3:ℝ))/1280000 by ring]

#print axioms sharp_growth
#print axioms conjecture_false
#print axioms size_encoding
#print axioms upper_log
#print axioms lower_log
end
end SP
