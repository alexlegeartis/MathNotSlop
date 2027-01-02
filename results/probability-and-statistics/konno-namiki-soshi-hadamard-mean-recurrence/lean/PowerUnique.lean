import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Filter Topology
namespace ScalarWalk
lemma zero_head {δ : ℝ} (hd : 0 < δ) (a : ℕ → ℝ)
    (h : ∀ z : ℝ, 0 < z → z < δ → HasSum (fun n => a n*z^n) 0) :
    a 0 = 0 := by
  let r := δ/2
  have hr : 0 < r := half_pos hd
  have hlt : r < δ := half_lt_self hd
  have H := (h r hr hlt).summable.norm
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0:ℝ))
    (f := fun z n => a n*z^n) (g := fun n => a n*(0:ℝ)^n) H
    (fun n => ((continuous_const.mul (continuous_id.pow n)).continuousWithinAt :
      ContinuousWithinAt (fun z : ℝ => a n*z^n) (Set.Ioi 0) 0))
    (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
        with z hz hz' n
      have h0 : 0 < z := hz
      have h1 : z < r := hz'
      simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos h0,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h1.le _) (abs_nonneg _))
  have ht' : Tendsto (fun z : ℝ => ∑' n, a n*z^n) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
      with z hz hz'
    exact (h z hz hz').tsum_eq.symm
  have e := tendsto_nhds_unique ht ht'
  rw [tsum_eq_single 0] at e
  · simpa using e
  · intro n hn; simp [zero_pow hn]
lemma zero_all {δ : ℝ} (hd : 0 < δ) (a : ℕ → ℝ)
    (h : ∀ z : ℝ, 0 < z → z < δ → HasSum (fun n => a n*z^n) 0) (k : ℕ) :
    a k = 0 := by
  induction k generalizing a with
  | zero => exact zero_head hd a h
  | succ k ih =>
    refine ih (fun i => a (i+1)) ?_
    intro z hz hδ
    have hs := (hasSum_nat_add_iff' 1).mpr (h z hz hδ)
    have hh : HasSum (fun n : ℕ => a (n+1)*z^(n+1)) 0 := by
      simpa [zero_head hd a h] using hs
    have hdiv := hh.mul_right z⁻¹
    simpa [pow_succ,mul_assoc,hz.ne'] using hdiv
lemma power_unique (a b : ℕ → ℝ) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ z : ℝ, 0 < z → z < δ → ∃ p : ℝ, HasSum (fun n => a n*z^n) p ∧
      HasSum (fun n => b n*z^n) p) : a=b := by
  funext k
  apply sub_eq_zero.mp
  refine zero_all hd (fun n => a n - b n) ?_ k
  intro z hz hl
  obtain ⟨p,ha,hb⟩ := h z hz hl
  simpa [sub_mul] using ha.sub hb
noncomputable def leg (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => ((2*(n:ℝ)+3)*x*leg x (n+1)-((n:ℝ)+1)*leg x n)/((n:ℝ)+2)
def LegendreGF : Prop := ∀ x z : ℝ, |x| ≤ 1 → |z| < 1 →
  HasSum (fun n => leg x n*z^n) (1/Real.sqrt (1-2*x*z+z^2))
end ScalarWalk
