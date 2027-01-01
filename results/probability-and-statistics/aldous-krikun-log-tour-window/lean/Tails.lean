import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Filter Topology
namespace AK
variable {V m P : ℕ → ℝ} {C s t : ℝ}

lemma log_m_small (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => Real.log (m n) / m n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm

lemma tail_upper (hm : Tendsto m atTop atTop) (hv : Tendsto V atTop atTop)
    (ht : Tendsto (fun n => Real.log (V n) / m n) atTop (𝓝 t)) (hs : t < s)
    (hp : ∀ᶠ n in atTop, 0 ≤ P n ∧ P n ≤ C * V n * Real.exp (-s * m n)) :
    Tendsto P atTop (𝓝 0) := by
  have H : Tendsto (fun n => s*m n - Real.log (V n)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hm.atTop_mul_const (show 0 < (s-t)/2 by linarith))
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      ht.eventually_lt_const (show t < (s+t)/2 by linarith)] with n h hn
    have hu := (div_lt_iff₀ h).mp hn
    change m n * ((s-t)/2) ≤ s*m n - Real.log (V n)
    linarith
  have he : Tendsto (fun n => C * Real.exp (-(s*m n - Real.log (V n)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp H)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (hp.mono fun _ h => h.1) ?_
  filter_upwards [hp, hv.eventually (eventually_gt_atTop 0)] with n h hn
  apply h.2.trans
  rw [show -(s*m n - Real.log (V n)) = Real.log (V n) + -s*m n by ring,
    Real.exp_add,Real.exp_log hn,mul_assoc]

lemma tail_lower (d : ℕ) (hm : Tendsto m atTop atTop) (hv : Tendsto V atTop atTop)
    (hc : 0 < C) (hs : s < t)
    (ht : ∀ᶠ n in atTop, t ≤ Real.log (V n) / m n)
    (hp : ∀ᶠ n in atTop, P n ≤ 1 ∧
      1-P n ≤ Real.exp (-(C * V n / (m n)^d * Real.exp (-s * m n)))) :
    Tendsto P atTop (𝓝 1) := by
  have H : Tendsto (fun n => Real.log (V n) - d*Real.log (m n) + -s*m n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hm.atTop_mul_const (show 0 < (t-s)/2 by linarith))
    have L : Tendsto (fun n => (d:ℝ)*(Real.log (m n)/m n)) atTop (𝓝 0) := by
      simpa using (log_m_small hm).const_mul (d:ℝ)
    filter_upwards [hm.eventually (eventually_gt_atTop 0), ht,
      L.eventually_lt_const (show 0 < (t-s)/2 by linarith)] with n hn h hL
    rw [← mul_div_assoc] at hL
    have h1 := (le_div_iff₀ hn).mp h
    have h2 := (div_lt_iff₀ hn).mp hL
    change m n * ((t-s)/2) ≤ Real.log (V n) - d*Real.log (m n) + -s*m n
    linarith
  have HH : Tendsto (fun n => C * V n / (m n)^d * Real.exp (-s*m n)) atTop atTop := by
    refine ((Real.tendsto_exp_atTop.comp H).atTop_mul_const hc).congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      hv.eventually (eventually_gt_atTop 0)] with n hn hV
    change Real.exp (Real.log (V n) - d*Real.log (m n) + -s*m n) * C = _
    rw [Real.exp_add,Real.exp_sub,Real.exp_log hV,Real.exp_nat_mul,Real.exp_log hn]
    ring
  have L := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp HH)
  have LL : Tendsto (fun n => 1-Real.exp (-(C*V n/(m n)^d * Real.exp (-s*m n)))) atTop (𝓝 1) := by
    simpa using L.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' LL tendsto_const_nhds ?_
    (hp.mono fun _ h => h.1)
  filter_upwards [hp] with n hn
  linarith [hn.2]
end AK
