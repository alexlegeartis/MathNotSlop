import BarrierCutoff
import FloorLimits
open Filter Topology
namespace OSP.Erdos413

theorem floor_linear_ratio {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun L : ℝ => (⌊ε*L⌋₊:ℝ)/L) atTop (𝓝 ε) := by
  have H := BalancedPrimeMass.floor_ratio_limit.comp (Tendsto.const_mul_atTop hε tendsto_id)
  have J := H.const_mul ε
  rw [mul_one] at J
  refine J.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change ε * ((⌊ε*L⌋₊:ℝ)/(ε*L)) = (⌊ε*L⌋₊:ℝ)/L
  field_simp [hε.ne',hL.ne']

theorem upperIndex_actual_eventually (C : ℝ) :
    (fun x : ℕ => upperIndex C (scaleL x)) =ᶠ[atTop]
      (fun x => ⌊Real.exp (Real.log (x:ℝ)/(C*scaleL x^2))⌋₊) := by
  filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
  have H : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  unfold upperIndex upperLog
  have he : Real.exp (scaleL x) = Real.log (x:ℝ) := Real.exp_log H
  rw [he]

#print axioms floor_linear_ratio
#print axioms upperIndex_actual_eventually
end OSP.Erdos413
