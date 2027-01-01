import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Filter Topology
namespace Footrule

lemma inv_geometric_limit {r:ℝ} (hr:0<r):Tendsto (fun k:ℕ=>((1+r)^k)⁻¹) atTop (𝓝 0) := by
  simp_rw [←inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith))
lemma exists_quarter {r:ℝ} (hr:0<r):∃ k:ℕ,0<k ∧ ((1+r)^k)⁻¹≤1/4 := by
  have H := (inv_geometric_limit hr).eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))
  obtain ⟨k,hk,hp⟩:=(H.and (eventually_gt_atTop 0)).exists
  exact ⟨k,hp,hk.le⟩

/-- If the finite event tests have uniformly small stationary mass for fixed
large prefix and at most C(k) times the raw time ratio of exit mass, then
TV tends to one. This is purely a scalar statement. -/
lemma tv_limit {r : ℝ} (hr : 0 < r) (C f TV : ℕ → ℝ)
    (hf : Tendsto f atTop (𝓝 0)) (hut : ∀ᶠ n in atTop, TV n ≤ 1)
    (h : ∀ k : ℕ, 0 < k → ∀ n : ℕ, 2*k ≤ n →
      1 - f n * C k - ((1+r)^k)⁻¹ ≤ TV n) :
    Tendsto TV atTop (𝓝 1) := by
  have hgeo := inv_geometric_limit hr
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨k,hk,hpos⟩ := ((hgeo.eventually (eventually_lt_nhds
      (show (0:ℝ) < (1-b)/2 by linarith))).and (eventually_gt_atTop 0)).exists
    have hc : Tendsto (fun n => f n * C k) atTop (𝓝 0) := by
      simpa using hf.mul_const (C k)
    filter_upwards [hc.eventually (eventually_lt_nhds
      (show (0:ℝ) < (1-b)/2 by linarith)),eventually_ge_atTop (2*k)] with n hn hnk
    change ((1+r)^k)⁻¹ < (1-b)/2 at hk
    change f n * C k < (1-b)/2 at hn
    exact lt_of_lt_of_le (by linarith) (h k hpos n hnk)
  · intro b hb
    exact hut.mono fun n hn => hn.trans_lt hb

lemma log_ratio_limit : Tendsto (fun n:ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop
lemma nlogn_ratio {C:ℝ} {t:ℕ→ℕ}
    (h:∀ᶠ n in atTop,(t n:ℝ)≤C*(n:ℝ)*Real.log (n:ℝ)):
    Tendsto (fun n=>(t n:ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
  have H : Tendsto (fun n:ℕ=>C*(Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 0) := by
    simpa using log_ratio_limit.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall fun n=>div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
    have hnp:0<(n:ℝ):=by exact_mod_cast hp
    calc
      _ ≤ C*(n:ℝ)*Real.log (n:ℝ)/(n:ℝ)^2:=div_le_div_of_nonneg_right hn (sq_nonneg _)
      _ = _ := by field_simp [hnp.ne']

#print axioms inv_geometric_limit
#print axioms tv_limit
#print axioms nlogn_ratio
end Footrule
