import Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace ST
open Set Filter
open scoped Topology
noncomputable section

theorem term_cont (ν : ℝ) (n : ℕ) : ContinuousOn (fun x => term ν x n) (Ici 0) := by
  unfold term
  apply continuousOn_const.mul
  apply ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
  intro x hx
  left
  have hh : 0<N n^2+x := add_pos_of_pos_of_nonneg (sq_pos_of_pos (N_pos n)) hx
  exact hh.ne'

theorem M_cont {ν : ℝ} (hν : 1<ν) : ContinuousOn (M ν) (Ici 0) := by
  unfold M
  apply continuousOn_tsum (fun n => term_cont ν n) (term_summable hν le_rfl)
  intro n x hx
  rw [Real.norm_eq_abs,abs_of_pos (term_pos hx n)]
  exact term_le_zero (by linarith) hx n

theorem F_cont : ContinuousOn F (Ici 0) := M_cont (by norm_num)

theorem kterm_cont (n : ℕ) : Continuous (fun t => kterm t n) := by unfold kterm; fun_prop

theorem A_contOn_Ici {b : ℝ} (hb : 0<b) : ContinuousOn A (Ici b) := by
  unfold A
  apply ContinuousOn.mul (continuousOn_const.mul continuousOn_id)
  apply continuousOn_tsum (fun n => (kterm_cont n).continuousOn) (kterm_summable hb)
  intro n t ht
  rw [Real.norm_eq_abs,abs_of_pos (kterm_pos t n)]
  unfold kterm
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sq_nonneg (N n)) (sub_nonneg.mpr ht)])) (N_pos n).le

theorem A_cont : ContinuousOn A (Ioi 0) := by
  intro t ht
  have hb : 0<t/2 := by change 0<t at ht; linarith
  have hn : Ici (t/2)∈𝓝 t := Ici_mem_nhds (by linarith)
  exact ((A_contOn_Ici hb).continuousAt hn).continuousWithinAt

theorem zterm_cont (n : ℕ) : Continuous (fun s => zterm s n) := by
  unfold zterm
  apply (continuous_const.rpow continuous_neg)
  intro _
  exact Or.inl (N_pos n).ne'

theorem zeta_contOn_Ici {b : ℝ} (hb : 1<b) : ContinuousOn zeta (Ici b) := by
  unfold zeta
  apply continuousOn_tsum (fun n => (zterm_cont n).continuousOn) (zterm_summable hb)
  intro n s hs
  rw [Real.norm_eq_abs,abs_of_pos (zterm_pos _ _)]
  unfold zterm
  change b≤s at hs
  exact Real.rpow_le_rpow_of_exponent_le (N_one_le n) (by linarith)

theorem zeta_cont : ContinuousOn zeta (Ioi 1) := by
  intro s hs
  have hb : 1<(s+1)/2 := by change 1<s at hs; linarith
  have hn : Ici ((s+1)/2)∈𝓝 s := Ici_mem_nhds (by linarith)
  exact ((zeta_contOn_Ici hb).continuousAt hn).continuousWithinAt

theorem gamma_cont : ContinuousOn Real.Gamma (Ioi 0) := by
  exact Real.differentiableOn_Gamma_Ioi.continuousOn

theorem ratio_cont {μ : ℝ} (hμ : 0<μ) : ContinuousOn (ratio μ) (Ici 0) := by
  unfold ratio
  refine ContinuousOn.div (continuousOn_const.mul (M_cont (by linarith))) 
    (continuousOn_const.mul (F_cont.rpow_const (fun x hx=>Or.inl (F_pos hx).ne'))) ?_
  intro x hx
  exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (F_pos hx) μ).ne'

theorem ratio_limit_zero {μ : ℝ} (hμ : 0<μ) :
    Tendsto (ratio μ) (𝓝[>] 0) (𝓝 (leftRatio μ)) := by
  rw [← ratio_zero hμ]
  exact ((ratio_cont hμ) 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self

end
end ST
