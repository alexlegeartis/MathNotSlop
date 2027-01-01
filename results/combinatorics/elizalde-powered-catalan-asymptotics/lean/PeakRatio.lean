import Peak
open Filter Topology Real
namespace TouchPeak
noncomputable section
lemma adjacent_h : Tendsto (fun n => h (n+1)/h n) atTop (𝓝 1) := by
  have H := (tendsto_inv_atTop_zero.comp diverge).const_add (1:ℝ)
  rw [add_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · exact (le_div_iff₀ (pos n)).mpr (by rw [one_mul]; exact hmono.monotone (Nat.le_succ n))
  · change h (n+1)/h n ≤ 1 + (h n)⁻¹
    rw [div_le_iff₀ (pos n),add_mul,one_mul,inv_mul_cancel₀ (pos n).ne']
    exact increment n

def peakExp (n : ℕ) := exp (phi n (h n))
lemma adjacent_peak : Tendsto (fun n => peakExp (n+1)/peakExp n/h n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds adjacent_h
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · unfold peakExp
    rw [← exp_sub, le_div_iff₀ (pos n),one_mul]
    simpa only [Real.exp_log (pos n)] using Real.exp_le_exp.mpr (envelope n).1
  · unfold peakExp
    rw [← exp_sub]
    apply div_le_div_of_nonneg_right _ (pos n).le
    simpa only [Real.exp_log (pos (n+1))] using Real.exp_le_exp.mpr (envelope n).2

lemma adjacent_log : Tendsto (fun n => log (h (n+1))/log (h n)) atTop (𝓝 1) := by
  have H := (adjacent_h.log one_ne_zero).mul
    (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp diverge))
  rw [log_one,zero_mul] at H
  have G := H.add_const 1
  rw [zero_add] at G
  refine G.congr' (Eventually.of_forall fun n => ?_)
  have hp : 0 < log (h n) := by
    have H' := Real.log_le_log (Real.exp_pos 1) (lower n)
    rw [Real.log_exp] at H'
    linarith
  change log (h (n+1)/h n) * (log (h n))⁻¹ + 1 = _
  rw [Real.log_div (pos (n+1)).ne' (pos n).ne',← div_eq_mul_inv,sub_div,
    div_self hp.ne',sub_add_cancel]
end
end TouchPeak
