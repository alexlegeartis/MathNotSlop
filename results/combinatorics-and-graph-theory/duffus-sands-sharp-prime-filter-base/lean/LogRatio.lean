import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Filter Topology
namespace DS
lemma log_ratio {b : ℕ → ℝ} (hpos : ∀ᶠ n in atTop,0<b n)
    (hu : ∀ᶠ n : ℕ in atTop,b n≤(n:ℝ)^(2/((n:ℝ)-1)))
    (hl : ∀ ε : ℝ,0<ε→ε<1→∀ᶠ n : ℕ in atTop, Real.exp (2*(1-ε)*Real.log n/n)≤b n) :
    Tendsto (fun n : ℕ=>Real.log (b n)/(2*Real.log n/n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d,hd,hd1⟩ := exists_between (show max a 0 < 1 from max_lt ha zero_lt_one)
    have hda := (max_lt_iff.mp hd).1
    have hd0 := (max_lt_iff.mp hd).2
    filter_upwards [ht.eventually (eventually_gt_atTop 1),hl (1-d) (by linarith) (by linarith)] with n hn h
    change 1 < (n:ℝ) at hn
    have hp := Real.log_pos hn
    have hn0 : 0 < (n:ℝ) := by linarith
    have hlog := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at hlog
    refine hda.trans_le ?_
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) hlog
  · intro a ha
    filter_upwards [ht.eventually (eventually_gt_atTop 1),
      ht.eventually (eventually_gt_atTop (1+1/(a-1))),hpos,hu] with n hn hna hb h
    change 1 < (n:ℝ) at hn
    change 1+1/(a-1) < (n:ℝ) at hna
    have hn0 : 0 < (n:ℝ) := by linarith
    have hm := sub_pos.mpr hn
    have hp := Real.log_pos hn
    have hlog := Real.log_le_log hb h
    rw [Real.log_rpow hn0] at hlog
    have hn' : (n:ℝ) < a*((n:ℝ)-1) := by
      have hh := (div_lt_iff₀ (sub_pos.mpr ha)).mp (show 1/(a-1)<(n:ℝ)-1 by linarith)
      linarith
    rw [div_lt_iff₀ (by positivity)]
    refine hlog.trans_lt ?_
    calc
      _ = (2/((n:ℝ)-1))*Real.log n := rfl
      _ < (a*2/(n:ℝ))*Real.log n := by
        apply mul_lt_mul_of_pos_right _ hp
        rw [div_lt_div_iff₀ hm hn0]; linarith
      _ = _ := by ring
end DS
