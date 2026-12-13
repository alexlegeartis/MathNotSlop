import BarrierActualGrid
import BarrierEntropyIntegral
import BarrierEntropyAssembly
open Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators
namespace OSP.Erdos413

theorem floor_grid_entropy {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun L => (∑ i ∈ Finset.range (numberLabels ε L),
      lowerEntropy ((labelCount ε i:ℝ)/L))/L) atTop (𝓝 (ε*3/4)) := by
  have hc : Continuous lowerEntropy := by
    have H (x : ℝ) : lowerEntropy x = x - x*Real.log x := by unfold lowerEntropy; ring
    convert continuous_id.sub Real.continuous_mul_log using 1
    funext x
    exact H x
  have H := floor_count_grid hε _ hc
  change Tendsto _ _ (𝓝 (ε * ∫ y in (0:ℝ)..1, y*(1-Real.log y))) at H
  rw [integral_barrier_lower_entropy,← mul_div_assoc] at H
  exact H

theorem unrounded_count_grid {ε : ℝ} (hε : 0<ε) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun L => (∑ i ∈ Finset.range (numberLabels ε L),
      f (((i+1:ℕ):ℝ)/(ε*L)))/L) atTop (𝓝 (ε * ∫ y in (0:ℝ)..1,f y)) := by
  have hm : Tendsto (numberLabels ε) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hε tendsto_id)
  have he : Tendsto (fun L:ℝ => (1/ε)/L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1/ε)
  have H := perturbed_right_riemann (numberLabels ε) (fun L i => ((i+1:ℕ):ℝ)/(ε*L))
    _ f hf hm he (by
      filter_upwards [eventually_gt_atTop (0:ℝ),hm.eventually_gt_atTop 0] with L hL hM
      intro i hi
      let m := numberLabels ε L
      let j : ℝ := ((i+1:ℕ):ℝ)
      have hjm : j≤m := by
        dsimp [j,m]
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hmf : (m:ℝ)≤ε*L := Nat.floor_le (mul_nonneg hε.le hL.le)
      have hmf' : ε*L<(m:ℝ)+1 := Nat.lt_floor_add_one _
      have hP : (0:ℝ)<m := Nat.cast_pos.mpr hM
      have hj : 0≤j := Nat.cast_nonneg _
      have htop : j/(m:ℝ)≤1 := (div_le_iff₀ hP).mpr (by simpa using hjm)
      have hle : j/(ε*L)≤j/(m:ℝ) := div_le_div_of_nonneg_left hj hP hmf
      refine ⟨⟨by positivity,hle.trans htop⟩,?_⟩
      change dist (j/(ε*L)) (j/(m:ℝ)) ≤ _
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hle),neg_sub,div_div]
      have hh := mul_le_mul_of_nonneg_right htop (sub_nonneg.mpr hmf)
      have h' : (j/(m:ℝ))*(ε*L-(m:ℝ)) ≤ 1 := by linarith
      have HH : (j/(m:ℝ)-j/(ε*L))*(ε*L) = (j/(m:ℝ))*(ε*L-(m:ℝ)) := by
        field_simp [hP.ne',hε.ne',hL.ne']
      apply (le_div_iff₀ (mul_pos hε hL)).mpr
      rwa [HH])
  refine ((floor_linear_ratio hε).mul H).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with L hM hL
  change ((numberLabels ε L:ℝ)/L)*(_/(numberLabels ε L:ℝ)) = _
  field_simp [Nat.cast_ne_zero.mpr hM.ne',hL.ne']

theorem unrounded_barrier_entropy {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun L => (∑ i ∈ Finset.range (numberLabels ε L),
      -(((i+1:ℕ):ℝ)/(ε*L) * Real.log (((i+1:ℕ):ℝ)/(ε*L))))/L) atTop (𝓝 (ε/4)) := by
  have H := unrounded_count_grid hε (fun x => -(x*Real.log x)) Real.continuous_mul_log.neg
  rw [integral_barrier_entropy,mul_one_div] at H
  exact H

#print axioms floor_grid_entropy
#print axioms unrounded_barrier_entropy
end OSP.Erdos413
