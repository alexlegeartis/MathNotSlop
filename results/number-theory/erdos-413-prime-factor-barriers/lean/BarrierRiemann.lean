import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators
namespace OSP.Erdos413

theorem unit_right_riemann (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f ((i+1:ℕ)/(n:ℝ))) / n)
      atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0:ℝ) 1) hf.continuousOn)
    (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (1/d))
  refine ⟨N, fun n hn => ?_⟩
  have hnR : (max 1 (1/d)) < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hnP : (0:ℝ) < n := zero_lt_one.trans <| (le_max_left _ _).trans_lt hnR
  have hsmall : (1:ℝ)/(n:ℝ)<d := by
    apply (div_lt_iff₀ hnP).2
    have := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hnR)
    simpa [mul_comm] using this
  let a (i : ℕ) : ℝ := (i:ℝ)/n
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a n = 1 := by simp [a,hnP.ne']
  have hm (i : ℕ) : a i ≤ a (i+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hnP.le
  have hcell (i : ℕ) : a (i+1) - a i = 1/(n:ℝ) := by
    simp [a, Nat.cast_add, add_div]
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) :
      ‖f (a (i+1))/n - ∫ x in a i..a (i+1), f x‖ ≤ (ε/2)/n := by
    have hb : a (i+1) ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) hnP.le
      · exact (div_le_iff₀ hnP).2 (by simpa using
          (show ((i+1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    have hh : ∀ x ∈ Set.uIoc (a i) (a (i+1)), ‖f (a (i+1)) - f x‖ ≤ ε/2 := by
      intro x hx
      rw [Set.uIoc_of_le (hm i)] at hx
      have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hnP.le).trans hx.1.le
      have hx1 : x ≤ 1 := hx.2.trans hb.2
      have hxD : dist (a (i+1)) x < d := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
        exact (sub_le_sub_left hx.1.le _).trans_lt (hcell i ▸ hsmall)
      simpa only [dist_eq_norm] using (hδ (a (i+1)) hb x ⟨hx0,hx1⟩ hxD).le
    have H := norm_integral_le_of_norm_le_const hh
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_const, hcell i] at H
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, one_mul] using H
  have htel := sum_integral_adjacent_intervals (a:=a) (n:=n) (μ := volume)
    (fun k _ => hf.intervalIntegrable (a k) (a (k+1)))
  rw [ha0, ha1] at htel
  have hmSum : (∑ i ∈ Finset.range n, f (a (i+1))) / (n:ℝ) =
      ∑ i ∈ Finset.range n, f (a (i+1)) / (n:ℝ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  change dist ((∑ i ∈ Finset.range n, f (a (i+1))) / (n:ℝ)) _ < ε
  rw [Real.dist_eq, ← htel, hmSum, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖f (a (i+1))/n - ∫ x in a i..a (i+1), f x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, ε/2/(n:ℝ) := Finset.sum_le_sum hstep
    _ = ε/2 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_comm, div_mul_cancel₀ _ hnP.ne']
    _ < ε := by linarith

#print axioms unit_right_riemann
end OSP.Erdos413
