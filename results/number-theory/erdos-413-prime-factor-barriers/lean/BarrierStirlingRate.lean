import BarrierGridLimits
open Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators
namespace OSP.Erdos413

theorem factorial_error_rate (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun L : ℝ => (∑ i ∈ Finset.range (numberLabels ε L),
      logFactorialError (labelCount ε i))/L^2) atTop (𝓝 0) := by
  have H := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rw [zero_add] at H
  have HH := (floor_linear_ratio hε).mul H
  rw [mul_zero] at HH
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HH ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with L hL
    have Hpos : 0<⌊L⌋₊ := by
      by_contra! h
      have hh : ⌊L⌋₊=0 := by omega
      have Hf := Nat.lt_floor_add_one L
      rw [hh] at Hf
      norm_num at Hf
      linarith
    have Hbound i (hi:i∈Finset.range (numberLabels ε L)) : labelCount ε i ≤ ⌊L⌋₊ := by
      apply Nat.floor_mono
      apply (div_le_iff₀ hε).mpr
      have h := Finset.mem_range.mp hi
      have hh : (((i+1:ℕ):ℝ)) ≤ numberLabels ε L := by exact_mod_cast Nat.succ_le_of_lt h
      exact hh.trans (by
        rw [mul_comm L]
        exact Nat.floor_le (mul_nonneg hε.le (by linarith)))
    exact div_nonneg (logFactorialError_sum _ _ _ Hpos Hbound).1 (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with L hL
    have Hpos : 0<⌊L⌋₊ := by
      by_contra! h
      have hh : ⌊L⌋₊=0 := by omega
      have Hf := Nat.lt_floor_add_one L
      rw [hh] at Hf
      norm_num at Hf
      linarith
    have Hbound i (hi:i∈Finset.range (numberLabels ε L)) : labelCount ε i ≤ ⌊L⌋₊ := by
      apply Nat.floor_mono
      apply (div_le_iff₀ hε).mpr
      have h := Finset.mem_range.mp hi
      have hh : (((i+1:ℕ):ℝ)) ≤ numberLabels ε L := by exact_mod_cast Nat.succ_le_of_lt h
      exact hh.trans (by
        rw [mul_comm L]
        exact Nat.floor_le (mul_nonneg hε.le (by linarith)))
    have HH := (logFactorialError_sum _ _ _ Hpos Hbound).2
    rw [Finset.card_range] at HH
    have Hlog := Real.log_le_log (Nat.cast_pos.mpr Hpos) (Nat.floor_le (show 0≤L by linarith))
    have HB := HH.trans (mul_le_mul_of_nonneg_left (show 1+Real.log (⌊L⌋₊:ℝ) ≤ 1+Real.log L by linarith only [Hlog])
      (Nat.cast_nonneg (α:=ℝ) (numberLabels ε L)))
    have HC := div_le_div_of_nonneg_right HB (sq_nonneg L)
    refine HC.trans_eq ?_
    change (numberLabels ε L:ℝ)*(1+Real.log L)/L^2 = (numberLabels ε L:ℝ)/L*(L⁻¹+Real.log L/L)
    field_simp [show L≠0 by linarith]
    <;> ring

#print axioms factorial_error_rate
end OSP.Erdos413
