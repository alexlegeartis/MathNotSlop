import BarrierPerturbedGrid
open Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def labelCount (ε : ℝ) (i : ℕ) : ℕ := ⌊((i+1:ℕ):ℝ)/ε⌋₊
noncomputable def numberLabels (ε L : ℝ) : ℕ := ⌊ε*L⌋₊

theorem floor_grid_estimate {ε L : ℝ} (hε : 0<ε) (hL : 0<L)
    {i : ℕ} (hi : i < numberLabels ε L) :
    let m := numberLabels ε L
    let j := ((i+1:ℕ):ℝ)
    let k := (labelCount ε i : ℝ)
    k/L ∈ Set.Icc (0:ℝ) 1 ∧ dist (k/L) (j/(m:ℝ)) ≤ (1+1/ε)/L := by
  dsimp only
  set m := numberLabels ε L
  change i<m at hi
  set j := ((i+1:ℕ):ℝ)
  set k := (labelCount ε i : ℝ)
  have hj : 0≤j := Nat.cast_nonneg _
  have hjm : j≤m := by
    dsimp [j]
    exact_mod_cast Nat.succ_le_of_lt hi
  have hm : (0:ℝ)<m := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hi)
  have hmf : (m:ℝ)≤ε*L := Nat.floor_le (mul_nonneg hε.le hL.le)
  have hmf' : ε*L<(m:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k≤j/ε := Nat.floor_le (div_nonneg hj hε.le)
  have hk' : j/ε<k+1 := Nat.lt_floor_add_one _
  have hkg : k/L ≤ j/(m:ℝ) := by
    calc
      _ ≤ (j/ε)/L := div_le_div_of_nonneg_right hk hL.le
      _ = j/(ε*L) := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_left hj hm hmf
  have htop : j/(m:ℝ)≤1 := (div_le_iff₀ hm).mpr (by simpa using hjm)
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hL.le,hkg.trans htop⟩,?_⟩
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hkg),neg_sub]
  have h1 : j/(m:ℝ)-j/(ε*L) ≤ (1/ε)/L := by
    rw [div_div]
    have hh := mul_le_mul_of_nonneg_right htop (sub_nonneg.mpr hmf)
    have h' : (j/(m:ℝ))*(ε*L-(m:ℝ)) ≤ 1 := by linarith
    have H : (j/(m:ℝ)-j/(ε*L))*(ε*L) = (j/(m:ℝ))*(ε*L-(m:ℝ)) := by
      field_simp [hm.ne',hε.ne',hL.ne']
    apply (le_div_iff₀ (mul_pos hε hL)).mpr
    rwa [H]
  have h2 : j/(ε*L)-k/L ≤ 1/L := by
    rw [← div_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  rw [add_div]
  linarith

theorem floor_count_grid {ε : ℝ} (hε : 0<ε) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun L => (∑ i ∈ Finset.range (numberLabels ε L), f ((labelCount ε i:ℝ)/L))/L)
      atTop (𝓝 (ε * ∫ y in (0:ℝ)..1,f y)) := by
  have hm : Tendsto (numberLabels ε) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hε tendsto_id)
  have he : Tendsto (fun L:ℝ => (1+1/ε)/L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1+1/ε)
  have H := perturbed_right_riemann (numberLabels ε) (fun L i => (labelCount ε i:ℝ)/L)
    _ f hf hm he (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      intro i hi
      exact floor_grid_estimate hε hL (Finset.mem_range.mp hi))
  refine ((floor_linear_ratio hε).mul H).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with L hM hL
  change ((numberLabels ε L:ℝ)/L)*(_/(numberLabels ε L:ℝ)) = _
  field_simp [Nat.cast_ne_zero.mpr hM.ne',hL.ne']

#print axioms floor_count_grid
end OSP.Erdos413
