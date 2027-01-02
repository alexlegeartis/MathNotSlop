import Threshold
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Topology Real Asymptotics
namespace Blocks
lemma log_k_top : Tendsto (fun k:ℕ=>Real.log (k:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma cast_top : Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
lemma log_shift_bound : ∀ᶠ k:ℕ in atTop,
    Real.log ((k:ℝ)+shift)≤2*Real.log (k:ℝ) := by
  filter_upwards [cast_top.eventually_ge_atTop shift, log_k_top.eventually_ge_atTop (Real.log 2),
    eventually_gt_atTop 0] with k hk hlog hk0
  have E : (k:ℝ)+shift≤2*(k:ℝ) := by linarith
  have H := Real.log_le_log (by unfold shift; positivity : 0<(k:ℝ)+shift) E
  rw [Real.log_mul (by norm_num) (by exact_mod_cast hk0.ne')] at H
  linarith
lemma log_shift_pos (k:ℕ) : 0<Real.log ((k:ℝ)+shift) := by
  apply Real.log_pos
  have H : 1<shift := by unfold shift; exact Real.one_lt_exp_iff.2 (Real.exp_pos _)
  linarith [Nat.cast_nonneg (α:=ℝ) k]
lemma llog_small : ∀ᶠ k:ℕ in atTop, 9*llog k+1≤Real.log (k:ℝ)/4 := by
  filter_upwards [log_shift_bound,log_k_top.eventually_ge_atTop 40000] with k hs hL
  let L := Real.log (k:ℝ)
  have hp : 0<L := by dsimp [L]; linarith
  have H : llog k≤Real.log (2*L) := Real.log_le_log (log_shift_pos k) hs
  have J := Real.log_le_rpow_div (show 0≤2*L by positivity) (show (0:ℝ)<1/2 by norm_num)
  rw [←Real.sqrt_eq_rpow] at J
  have h1 := Real.sq_sqrt hp.le
  have h2 := Real.sq_sqrt (show 0≤2*L by positivity)
  have h3 : Real.sqrt (2*L)≤2*Real.sqrt L := by
    by_contra! h
    have H' := mul_self_lt_mul_self (show 0≤2*Real.sqrt L by positivity) h
    nlinarith
  have h4 : 200≤Real.sqrt L := by
    have H' := Real.sqrt_le_sqrt (show (40000:ℝ)≤L from hL)
    rw [show Real.sqrt 40000=200 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at H'
    exact H'
  have h5 : llog k≤4*Real.sqrt L := by linarith [H,J,h3]
  have h6 := mul_nonneg (Real.sqrt_nonneg L) (sub_nonneg.mpr h4)
  change 9*llog k+1≤L/4
  nlinarith [h1,h5,h6]
lemma llog_growth : ∀ᶠ k:ℕ in atTop,
    llog k ≤ 2*Real.log (Real.log (k:ℝ)) ∧ 0≤Real.log (Real.log (k:ℝ)) := by
  filter_upwards [log_shift_bound,log_k_top.eventually_ge_atTop 2] with k hs hL
  have hp : 0<Real.log (k:ℝ) := by linarith
  have H : llog k≤Real.log (2*Real.log (k:ℝ)) := Real.log_le_log (log_shift_pos k) hs
  rw [Real.log_mul (by norm_num) hp.ne'] at H
  have E := Real.log_le_log (by norm_num : (0:ℝ)<2) hL
  exact ⟨by linarith,Real.log_nonneg (by linarith)⟩
lemma g_norm {k:ℕ} (hk:0<k) : g k/Real.sqrt (k:ℝ)=3*Real.sqrt (llog k) := by
  have hp : 0<(k:ℝ) := by exact_mod_cast hk
  unfold g
  rw [Real.sqrt_mul hp.le]
  field_simp [Real.sqrt_ne_zero'.2 hp] <;> ring
lemma a_bigO : a =O[atTop] (fun k:ℕ=>Real.sqrt ((k:ℝ)*Real.log (Real.log (k:ℝ)))) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨5,?_⟩
  filter_upwards [llog_growth] with k hk
  have H : 0≤(k:ℝ)*Real.log (Real.log (k:ℝ)) := mul_nonneg (Nat.cast_nonneg _) hk.2
  have J := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk.1 (Nat.cast_nonneg k))
  have J' : Real.sqrt ((k:ℝ)*(2*Real.log (Real.log (k:ℝ)))) =
      Real.sqrt 2 * Real.sqrt ((k:ℝ)*Real.log (Real.log (k:ℝ))) := by
    rw [show (k:ℝ)*(2*Real.log (Real.log (k:ℝ)))=2*((k:ℝ)*Real.log (Real.log (k:ℝ))) by ring,Real.sqrt_mul (by norm_num)]
  rw [J'] at J
  have F : 3*Real.sqrt 2≤5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have E : g k≤5*Real.sqrt ((k:ℝ)*Real.log (Real.log (k:ℝ))) := by
    unfold g
    calc 3*Real.sqrt ((k:ℝ)*llog k) ≤ 3*(Real.sqrt 2*Real.sqrt ((k:ℝ)*Real.log (Real.log (k:ℝ)))) :=
          mul_le_mul_of_nonneg_left J (by norm_num)
      _ = (3*Real.sqrt 2)*Real.sqrt ((k:ℝ)*Real.log (Real.log (k:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right F (Real.sqrt_nonneg _)
  have ha : 0≤a k := (Real.sqrt_nonneg _).trans (a_lower k)
  simp only [Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (a_le_g _).trans E
end Blocks
