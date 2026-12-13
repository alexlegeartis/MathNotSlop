import RelativeTerms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology
namespace BalancedPrimeMass

theorem rpow_mul_stretched_decay {c d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    Tendsto (fun L : ℝ => L^c * Real.exp (-b*L^d)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c/d) b hb).comp
    (tendsto_rpow_atTop hd)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  change (L^d)^(c/d) * Real.exp (-b*L^d) = L^c * Real.exp (-b*L^d)
  rw [← Real.rpow_mul hL,show d*(c/d)=c by field_simp]

theorem stretched_decay_q {α β : ℝ} (hαβ : α<β) (hβ : β<1) :
    Tendsto (fun L : ℝ => L * Real.exp (-L^(1-α))) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ => Real.exp (-(1/2:ℝ)*L^(β-α))) atTop (𝓝 0) := by
  constructor
  · simpa only [Real.rpow_one,neg_one_mul] using
      (rpow_mul_stretched_decay (c := 1) (d := 1-α) (b := 1) (by linarith) (by norm_num))
  · simpa only [Real.rpow_zero,one_mul] using
      (rpow_mul_stretched_decay (c := 0) (d := β-α) (b := 1/2) (sub_pos.mpr hαβ) (by norm_num))

theorem sublinear_log_ratio {β : ℝ} (hβ : β<1) :
    Tendsto (fun L : ℝ => L^β/L) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0<1-β by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change L^(-(1-β)) = L^β/L
  rw [show -(1-β)=β-1 by ring,Real.rpow_sub hL,Real.rpow_one]

theorem gap_log_ratio {β : ℝ} (hβ : β<1) :
    Tendsto (fun L : ℝ => L/(L-L^β)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub (sublinear_log_ratio hβ)) (by norm_num)
  have h' : Tendsto (fun L : ℝ => 1/(1-L^β/L)) atTop (𝓝 1) := by
    change Tendsto (fun L : ℝ => 1/(1-L^β/L)) atTop (𝓝 (1/(1-0))) at h
    simpa only [sub_zero,div_one] using h
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
  have h0 : 0<L := by linarith
  have hpow : L^β<L := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hL hβ
  have hden : L-L^β ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpow)
  have hden' : 1-L^β/L ≠ 0 := by
    apply sub_ne_zero.mpr
    exact ne_of_gt ((div_lt_iff₀ h0).mpr (by simpa using hpow))
  field_simp
  <;> ring

theorem exp_sublinear_minus_linear {β c : ℝ} (hβ : β<1) (hc : 0<c) :
    Tendsto (fun L : ℝ => Real.exp (L^β-c*L)) atTop (𝓝 0) := by
  have ht := sublinear_log_ratio hβ
  have he := (tendsto_order.1 ht).2 (c/2) (by linarith)
  have hm := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (r := c/2) (by linarith) tendsto_id))
  apply squeeze_zero' (Eventually.of_forall (fun _ => (Real.exp_pos _).le)) _ hm
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with L h hL
  apply Real.exp_le_exp.mpr
  have hn := (div_lt_iff₀ hL).mp h
  change L^β-c*L ≤ -(c/2*L)
  linarith only [hn]

#print axioms stretched_decay_q
#print axioms gap_log_ratio
#print axioms exp_sublinear_minus_linear
end BalancedPrimeMass
