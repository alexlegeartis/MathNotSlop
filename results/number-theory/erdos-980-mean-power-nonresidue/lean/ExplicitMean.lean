import PrimeIndex

namespace Erd980

open Finset Filter
open scoped Topology BigOperators

/-- The exact prime-index series in Eq.(4) of the pinned note (zero-based indexing). -/
noncomputable def explicitConstant (M a d : ℕ) (s : ℝ) : ℝ :=
  ∑' j, (B M a d j - B M a d (j+1)) * (primeSeq j:ℝ)^s

lemma index_second_bound (hE : ElliottSecondPrior) {k M a : ℕ} (hk : k≠0) (hkM : k∣M)
    (ha : 0<a) (hd : 1<classDegree k a) : ∃ K : ℝ, 0≤K ∧
      ∀ᶠ X in atTop, (∑' j, indexMass k M a X j * (primeSeq j:ℝ)^2) ≤ K := by
  obtain ⟨K,hK,hl⟩ := class_second_bound hE hk hkM ha hd
  refine ⟨K,hK,?_⟩
  filter_upwards [hl] with X hX
  rw [prime_index_mass_sum hk hkM ha hd (fun m => (m:ℝ)^2)]
  change (∑' m, mass (least k) (classPrimes M a X) X m * (m:ℝ)^2) ≤ K at hX
  rwa [mass_sum] at hX

/-- Exact series, positive finite mean, and actual prime-sum limit on every
eligible reduced class. No generic existence of atom densities is used here:
the atom limits are the *explicit* Kummer and Chebotarev formula just proved. -/
theorem exact_class_mean (P : AlgebraPriors) (hE : ElliottSecondPrior) (hAP : APDensityPrior)
    {k M a : ℕ} (hk : k≠0) (hkM : k∣M) (hM : 2≤M) (ha : Reduced M a)
    (hd : 1<classDegree k a) (s : ℝ) (hs : 0<s) (hs2 : s<2) :
    Summable (fun j => (B M a (classDegree k a) j-B M a (classDegree k a) (j+1)) * (primeSeq j:ℝ)^s) ∧
    0 < explicitConstant M a (classDegree k a) s ∧
    Tendsto (classMean k M a s) atTop (𝓝 (explicitConstant M a (classDegree k a) s)) := by
  let ρ := fun j => B M a (classDegree k a) j-B M a (classDegree k a) (j+1)
  let μ := indexMass k M a
  have hμ : ∀ X j,0≤μ X j := fun X j => mass_nonneg _ _ _ _
  have hlim : ∀ j, Tendsto (fun X => μ X j) atTop (𝓝 (ρ j)) := indexMass_tendsto P hk hkM hM ha hd
  obtain ⟨K,hK,hKB⟩ := index_second_bound hE hk hkM ha.1 hd
  have hsm : ∀ X, Summable (fun j => μ X j * (primeSeq j:ℝ)^2) := fun X => mass_summable _ _ _ _
  have hsmall : ∀ δ>0, ∃ N : ℕ, ∀ j≥N, (primeSeq j:ℝ)^s ≤ δ*(primeSeq j:ℝ)^2 := by
    intro δ hδ
    obtain ⟨N,hN⟩ := power_small s hs2 δ hδ
    exact ⟨N,fun j hj => hN _ (hj.trans (primeSeq_ge j))⟩
  obtain ⟨hρw,hl⟩ := weighted_limit hμ (fun j => sq_nonneg (primeSeq j:ℝ))
    (fun j => Real.rpow_nonneg (by positivity) s) hK hlim hsm hKB hsmall
  have hsmall1 : ∀ δ>0, ∃ N : ℕ, ∀ j≥N, (1:ℝ) ≤ δ*(primeSeq j:ℝ)^2 := by
    intro δ hδ
    obtain ⟨N,hN⟩ := one_small δ hδ
    exact ⟨N,fun j hj => hN _ (hj.trans (primeSeq_ge j))⟩
  obtain ⟨hρsum,hρlim⟩ := weighted_limit hμ (fun j => sq_nonneg (primeSeq j:ℝ))
    (fun _ => zero_le_one) hK hlim hsm hKB hsmall1
  have hρsumm : Summable ρ := by simpa only [mul_one] using hρsum
  have hρtotal : Tendsto (fun X => scale X * ((classPrimes M a X).card:ℝ)) atTop (𝓝 (∑' j, ρ j)) := by
    convert hρlim using 1
    · funext X
      change scale X * ((classPrimes M a X).card:ℝ) = (∑' j, mass (idx k) (classPrimes M a X) X j * 1)
      rw [mass_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
    · simp
  have htot := tendsto_nhds_unique hρtotal (hAP M a hM ha)
  have hρn := density_nonneg hμ hlim
  have hpos : 0 < (∑' j, ρ j * (primeSeq j:ℝ)^s) := by
    have hle := hρsumm.tsum_le_tsum (fun j => le_mul_of_one_le_right (hρn j)
      (Real.one_le_rpow (by exact_mod_cast (primeSeq_prime j).one_lt.le) hs.le)) hρw
    rw [htot] at hle
    exact lt_of_lt_of_le (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<M))) hle
  refine ⟨hρw,hpos,?_⟩
  exact hl.congr (fun X => prime_index_mass_sum hk hkM ha.1 hd (fun m => (m:ℝ)^s))

/-- The series' coefficients are nonnegative; at index zero the tail density is
exactly the density of the whole reduced progression. -/
lemma B_coefficients (P : AlgebraPriors) (hAP : APDensityPrior) {k M a : ℕ} (hk:k≠0) (hkM:k∣M)
    (hM:2≤M) (ha:Reduced M a) (hd:1<classDegree k a) :
    B M a (classDegree k a) 0 = (Nat.totient M:ℝ)⁻¹ ∧
    ∀ j, 0≤ B M a (classDegree k a) j-B M a (classDegree k a) (j+1) := by
  constructor
  · have hl := prime_index_tail_limit P hk hkM hM ha hd 0
    simp [tailClass] at hl
    exact tendsto_nhds_unique hl (hAP M a hM ha)
  · intro j
    exact ge_of_tendsto (indexMass_tendsto P hk hkM hM ha hd j)
      (Eventually.of_forall (fun X => mass_nonneg _ _ _ _))

end Erd980
