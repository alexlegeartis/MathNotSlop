import ArrivalLimits
import StatMeasure
open MeasureTheory Set Filter Topology
namespace SP
noncomputable section
def G (n : ℕ) (ω : Ω) := stat n (xarr ω) logRank (fun _ => 1)
def B (w : ℕ→ℕ→ℝ) (n : ℕ) (ω : Ω) := stat n (xarr ω) logRank (w n)
lemma G_meas (n : ℕ) : Measurable (G n) := stat_meas xarr_meas (fun _ => measurable_const) n _
lemma B_meas (w : ℕ→ℕ→ℝ) (n : ℕ) : Measurable (B w n) := stat_meas xarr_meas (fun _ => measurable_const) n _
lemma G_mono (ω : Ω) : Monotone (fun n => G n ω) := fun n m h => stat_mono h .. 
end
end SP
