import Dirichlet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Set Finset Filter Topology
namespace AbelBridge
theorem cell_bounds {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (q-1)*zterm q (n+1) ≤ (N n)^(1-q) - (N (n+1))^(1-q) ∧
    (N n)^(1-q) - (N (n+1))^(1-q) ≤ (q-1)*zterm q n := by
  have hd : N (n+1) = N n+1 := by simp [N,add_assoc]
  have hl : N n < N (n+1) := by linarith
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^(1-q))
    (fun x => (1-q)*x^(-q)) hl
    (continuousOn_id.rpow_const (fun x hx => Or.inl ((N_pos n).trans_le hx.1).ne'))
    (fun x hx => by
      have hx' := ((N_pos n).trans hx.1).ne'
      simpa [show 1-q-1 = -q by ring] using Real.hasDerivAt_rpow_const (x:=x) (p:=1-q) (Or.inl hx'))
  rw [eq_div_iff (sub_ne_zero.mpr hl.ne'), show N (n+1)-N n=1 by linarith, mul_one] at he
  have h1 := Real.rpow_le_rpow_of_nonpos ((N_pos n).trans hc.1) hc.2.le (show -q ≤ 0 by linarith)
  have h2 := Real.rpow_le_rpow_of_nonpos (N_pos n) hc.1.le (show -q ≤ 0 by linarith)
  unfold zterm
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hq.le)]
  · linarith only [he,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hq.le)]

theorem residue_bounds {q : ℝ} (hq : 1 < q) : 1 ≤ (q-1)*zeta q ∧ (q-1)*zeta q ≤ q := by
  let S := fun n => ∑ i ∈ range n, zterm q i
  have h (n : ℕ) :
      1 - (N n)^(1-q) ≤ (q-1)*S n ∧
      (q-1)*S (n+1) ≤ q - (N n)^(1-q) := by
    induction n with
    | zero => simp [S,zterm,N]
    | succ n ih =>
      have add (k : ℕ) : S (k+1) = S k + zterm q k := sum_range_succ _ _
      constructor
      · rw [add n]; linarith only [ih.1,(cell_bounds hq n).2]
      · rw [add (n+1)]; linarith only [ih.2,(cell_bounds hq n).1]
  have ht : Tendsto N atTop atTop := tendsto_atTop_mono N_one_aux tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n => (N n)^(1-q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp ht
  have hs : Tendsto S atTop (𝓝 (zeta q)) := (zterm_summable hq).hasSum.tendsto_sum_nat
  have hS := hs.const_mul (q-1)
  constructor
  · simpa using le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=(1:ℝ))).sub hr) hS (fun n => (h n).1)
  · simpa using le_of_tendsto_of_tendsto' (hS.comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds (x:=q)).sub hr) (fun n => (h n).2)
where
  N_one_aux : ∀ n : ℕ, (n:ℝ) ≤ N n := fun n => by unfold N; linarith

theorem residue_one : Tendsto (fun q : ℝ => (q-1)*zeta q) (𝓝[>]1) (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with q hq using (residue_bounds hq).1
  · filter_upwards [self_mem_nhdsWithin] with q hq using (residue_bounds hq).2
end AbelBridge
