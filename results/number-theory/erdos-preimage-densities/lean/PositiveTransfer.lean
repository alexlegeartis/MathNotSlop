import MissingDensity

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity

noncomputable def cutDensity (D k : ℕ) : ℝ :=
 ((∑ x ∈ Finset.range D.factorial, profileLevel D k x : ℕ) : ℝ)/D.factorial

theorem cutDensity_error (D k : ℕ) (hD : 0<D) (b : ℝ)
    (hb : Tendsto (targetFraction k) atTop (𝓝 b)) :
    |b-cutDensity D k| ≤ 2*tailWeight D := by
  let c (N : ℕ) := (levelCount (shiftCut D) k N:ℝ)/N
  have hp : Tendsto (profileFraction D k) atTop (𝓝 (cutDensity D k)) :=
    periodic_density (profileLevel D k) (Nat.factorial_pos D)
      (profileLevel_periodic D k) (profileLevel_le_one D k)
  have hc : Tendsto c atTop (𝓝 (cutDensity D k)) := by
    have he : Tendsto (fun N : ℕ => (D:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D:ℝ)
    have he1 := hp.sub he
    have he2 := hp.add he
    rw [sub_zero] at he1
    rw [add_zero] at he2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he1 he2
    all_goals
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
      have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      have hg := level_gap D k N hD
      have h₁ : (levelCount (shiftCut D) k N : ℝ) ≤ ((∑ x ∈ Finset.range N, profileLevel D k x : ℕ):ℝ)+D := by exact_mod_cast hg.1
      have h₂ : ((∑ x ∈ Finset.range N, profileLevel D k x : ℕ):ℝ) ≤ (levelCount (shiftCut D) k N : ℝ)+D := by exact_mod_cast hg.2
      simp only [profileFraction,c]
      first | rw [←sub_div,div_le_div_iff_of_pos_right hn]; linarith | rw [←add_div,div_le_div_iff_of_pos_right hn]; linarith
  have ht := (hb.sub hc).abs
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  change |(levelCount shiftActual k N:ℝ)/N-(levelCount (shiftCut D) k N:ℝ)/N| ≤ _
  rw [←sub_div,abs_div,abs_of_pos hNp,div_le_iff₀ hNp]
  simpa [mul_assoc,mul_left_comm,mul_comm] using actual_cut_gap D k N

theorem positive_from_uniform_cuts (k : ℕ) (b c : ℝ)
    (hb : Tendsto (targetFraction k) atTop (𝓝 b))
    (hcut : ∀ᶠ D : ℕ in atTop, c ≤ cutDensity D k) : c ≤ b := by
  have he := tailWeight_tendsto.const_mul (2:ℝ)
  have ht := tendsto_const_nhds.sub he (a := c)
  simp only [mul_zero,sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [hcut,eventually_ge_atTop (1:ℕ)] with D hD hn
  have H := (abs_le.mp (cutDensity_error D k (by omega) b hb)).1
  linarith

#print axioms cutDensity_error
#print axioms positive_from_uniform_cuts

end ErdosMultiplicity
