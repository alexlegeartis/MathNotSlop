import RootPatterns

namespace Erd980

open Filter Finset
open scoped Topology BigOperators

noncomputable def classMean (k M a : ℕ) (s : ℝ) (X : ℕ) : ℝ :=
  scale X * ∑ p ∈ classPrimes M a X, (least k p : ℝ)^s

lemma classMean_atom_sum (k M a X : ℕ) (s : ℝ) :
    (∑' m, classMass k M a X m * (m:ℝ)^s) = classMean k M a s X :=
  mass_sum (least k) (classPrimes M a X) X (fun m => (m:ℝ)^s)

/-- The probability and all lower moments of the actual least-nonresidue distribution
are conserved, on every eligible reduced residue class. -/
theorem eligible_class_mean (hE : ElliottSecondPrior) (hCh : ChebotarevRootPatternPrior)
    (hAP : APDensityPrior) {k M a : ℕ} (hk : k ≠ 0) (hkM : k ∣ M)
    (hM : 2 ≤ M) (ha : Reduced M a) (hd : 1 < classDegree k a) :
    ∃ ρ : ℕ → ℝ, (∀ m, 0 ≤ ρ m) ∧ (∀ m, ¬m.Prime → ρ m = 0) ∧
      (∀ m, Tendsto (fun X => classMass k M a X m) atTop (𝓝 (ρ m))) ∧
      Summable ρ ∧ (∑' m, ρ m) = (Nat.totient M : ℝ)⁻¹ ∧
      ∀ s : ℝ, 0 < s → s < 2 →
        Summable (fun m => ρ m * (m:ℝ)^s) ∧ 0 < (∑' m, ρ m * (m:ℝ)^s) ∧
        Tendsto (classMean k M a s) atTop (𝓝 (∑' m, ρ m * (m:ℝ)^s)) := by
  choose ρ hρlim using (fun m => class_atom_density hCh hk hkM hM ha hd m)
  have hμ : ∀ X m, 0 ≤ classMass k M a X m := fun X m => mass_nonneg _ _ _ _
  have hρ := density_nonneg hμ hρlim
  have hρzero : ∀ m, ¬m.Prime → ρ m = 0 := by
    intro m hm
    have hl := hρlim m
    have hz : (fun X => classMass k M a X m) = fun _ => 0 := by
      funext X
      exact classMass_zero_composite hk hkM ha.1 hd hm
    rw [hz] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  obtain ⟨B,hB,hBound⟩ := class_second_bound hE hk hkM ha.1 hd
  have hsm : ∀ X, Summable (fun m => classMass k M a X m * (m:ℝ)^2) :=
    fun X => mass_summable _ _ _ _
  obtain ⟨hρsumm,hρsumlim⟩ := weighted_limit hμ (fun m => sq_nonneg (m:ℝ))
    (fun _ => zero_le_one) hB hρlim hsm hBound one_small
  have hρsum : Summable ρ := by simpa only [mul_one] using hρsumm
  have hρlimtotal : Tendsto (fun X => scale X * ((classPrimes M a X).card : ℝ)) atTop
      (𝓝 (∑' m, ρ m)) := by
    convert hρsumlim using 1
    · funext X
      change scale X * ((classPrimes M a X).card : ℝ) = (∑' m, mass (least k) (classPrimes M a X) X m * 1)
      rw [mass_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    · simp
  have ht := tendsto_nhds_unique hρlimtotal (hAP M a hM ha)
  refine ⟨ρ,hρ,hρzero,hρlim,hρsum,ht, ?_⟩
  intro s hs hs2
  obtain ⟨hsum,hl⟩ := weighted_limit hμ (fun m => sq_nonneg (m:ℝ))
    (fun m => Real.rpow_nonneg (by positivity) s) hB hρlim hsm hBound (power_small s hs2)
  have hpos : 0 < (∑' m, ρ m * (m:ℝ)^s) := by
    have hle : (∑' m, ρ m) ≤ (∑' m, ρ m * (m:ℝ)^s) := hρsum.tsum_le_tsum (fun m => by
      by_cases hp : m.Prime
      · have hm : (1:ℝ) ≤ m := by exact_mod_cast hp.one_lt.le
        have hpow : 1 ≤ (m:ℝ)^s := Real.one_le_rpow hm hs.le
        exact le_mul_of_one_le_right (hρ m) hpow
      · rw [hρzero m hp, zero_mul]) hsum
    rw [ht] at hle
    exact lt_of_lt_of_le (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<M))) hle
  refine ⟨hsum,hpos, ?_⟩
  exact hl.congr (fun X => classMean_atom_sum k M a X s)

lemma ineligible_class_mean {k M a : ℕ} (hk : k ≠ 0) (hkM : k ∣ M) (ha : 0 < a)
    (hd : classDegree k a = 1) {s : ℝ} (hs : 0 < s) : ∀ X, classMean k M a s X = 0 := by
  intro X
  unfold classMean
  apply mul_eq_zero_of_right _
  apply sum_eq_zero
  intro p hp
  obtain ⟨_,hprime,hcl⟩ := mem_classPrimes.mp hp
  letI : Fact p.Prime := ⟨hprime⟩
  rw [least_ineligible hk hkM ha hcl hd, Nat.cast_zero, Real.zero_rpow (ne_of_gt hs)]

/-- All reduced classes, not only p=1 (mod k), and all 0<s<2. -/
theorem every_class_mean (hE : ElliottSecondPrior) (hCh : ChebotarevRootPatternPrior)
    (hAP : APDensityPrior) {k M a : ℕ} (hk : k ≠ 0) (hkM : k ∣ M)
    (hM : 2 ≤ M) (ha : Reduced M a) {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ (0 < C ↔ 1 < classDegree k a) ∧
      Tendsto (classMean k M a s) atTop (𝓝 C) := by
  by_cases hd : 1 < classDegree k a
  · obtain ⟨ρ,_,_,_,_,_,h⟩ := eligible_class_mean hE hCh hAP hk hkM hM ha hd
    obtain ⟨_,hpos,hl⟩ := h s hs hs2
    exact ⟨_,hpos.le,by simp [hpos,hd],hl⟩
  · have hpos : 0 < classDegree k a := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hk)
    have heq : classDegree k a = 1 := by omega
    refine ⟨0,le_rfl,by simp [hd], ?_⟩
    have he := ineligible_class_mean hk hkM ha.1 heq hs
    simp only [show classMean k M a s = (fun _ => 0) from funext he, tendsto_const_nhds]

end Erd980
