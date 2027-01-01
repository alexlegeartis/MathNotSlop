import ClassMean

namespace Erd980

open Filter Finset
open scoped Topology BigOperators

noncomputable def reducedClasses (M : ℕ) : Finset ℕ := (range M).filter (fun a => Nat.Coprime a M)

lemma mem_reducedClasses_iff {M a : ℕ} (hM : 2 ≤ M) :
    a ∈ reducedClasses M ↔ Reduced M a := by
  simp only [reducedClasses, Finset.mem_filter, Finset.mem_range, Reduced]
  constructor
  · rintro ⟨hlt,hc⟩
    have hp : 0 < a := by
      by_contra! h
      have he : a=0 := by omega
      rw [he, Nat.Coprime, Nat.gcd_zero_left] at hc
      omega
    exact ⟨hp,hlt,hc⟩
  · rintro ⟨_,hlt,hc⟩
    exact ⟨hlt,hc⟩

lemma rem_reduced_iff {p M : ℕ} (hM : 0 < M) :
    p % M ∈ reducedClasses M ↔ Nat.Coprime p M := by
  simp only [reducedClasses, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hM, true_and, Nat.Coprime]
  rw [← Nat.gcd_rec, Nat.gcd_comm]

noncomputable def allMean (k : ℕ) (s : ℝ) (X : ℕ) : ℝ :=
  scale X * ∑ p ∈ primesLE X, (least k p : ℝ)^s

noncomputable def remainderMean (k : ℕ) (s : ℝ) (X : ℕ) : ℝ :=
  scale X * ∑ p ∈ (primesLE X).filter (fun p => p % k ∉ reducedClasses k), (least k p : ℝ)^s

lemma allMean_split (k : ℕ) (s : ℝ) (X : ℕ) : allMean k s X =
    (∑ a ∈ reducedClasses k, classMean k k a s X) + remainderMean k s X := by
  classical
  have h : (∑ a ∈ reducedClasses k, ∑ p ∈ classPrimes k a X, (least k p : ℝ)^s) =
      ∑ p ∈ (primesLE X).filter (fun p => p % k ∈ reducedClasses k), (least k p : ℝ)^s := by
    unfold classPrimes
    exact Finset.sum_fiberwise_eq_sum_filter _ _ (fun p => p%k) _
  unfold allMean classMean remainderMean
  rw [← mul_sum, h, ← mul_add, Finset.sum_filter_add_sum_filter_not]

lemma remainder_subset {k X : ℕ} (hk : 2 ≤ k) :
    (primesLE X).filter (fun p => p % k ∉ reducedClasses k) ⊆ range (k+1) := by
  intro p hp
  obtain ⟨hp,hbad⟩ := Finset.mem_filter.mp hp
  have hprime := (mem_primesLE.mp hp).2
  rw [rem_reduced_iff (by omega : 0<k), hprime.coprime_iff_not_dvd, not_not] at hbad
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hbad))

lemma scale_tendsto_zero : Tendsto scale atTop (𝓝 0) := by
  change Tendsto (fun X : ℕ => Real.log (X:ℝ) / X) atTop (𝓝 0)
  simpa only [scale, Function.comp_def, id_eq] using
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- The excluded primes are precisely among the finitely many prime divisors of k. -/
lemma remainder_tendsto_zero {k : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    Tendsto (remainderMean k s) atTop (𝓝 0) := by
  let A := ∑ p ∈ range (k+1), (least k p : ℝ)^s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun X => scale X * A) atTop (𝓝 0) by simpa using scale_tendsto_zero.mul_const A)
  · intro X
    apply mul_nonneg (scale_nonneg X)
    exact sum_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
  · intro X
    apply mul_le_mul_of_nonneg_left _ (scale_nonneg X)
    exact sum_le_sum_of_subset_of_nonneg (remainder_subset hk) (fun _ _ _ => Real.rpow_nonneg (by positivity) _)

/-- Full all-eligible-prime moment theorem in the original x/log x normalization.
No reduction to p=1 (mod k) has been substituted for the source statement. -/
theorem all_primes_mean (hE : ElliottSecondPrior) (hCh : ChebotarevRootPatternPrior)
    (hAP : APDensityPrior) {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (allMean k s) atTop (𝓝 C) := by
  have hclass : ∀ a ∈ reducedClasses k, ∃ C : ℝ, 0 ≤ C ∧ (0<C ↔ 1<classDegree k a) ∧
      Tendsto (classMean k k a s) atTop (𝓝 C) := by
    intro a ha
    exact every_class_mean hE hCh hAP (by omega) (dvd_refl k) hk ((mem_reducedClasses_iff hk).mp ha) hs hs2
  choose C hC using hclass
  let D : ℕ → ℝ := fun a => if h : a ∈ reducedClasses k then C a h else 0
  have hD (a : ℕ) (ha : a ∈ reducedClasses k) : 0 ≤ D a ∧ (0<D a ↔ 1<classDegree k a) ∧
      Tendsto (classMean k k a s) atTop (𝓝 (D a)) := by
    simpa [D, ha] using hC a ha
  have hone : 1 ∈ reducedClasses k := by
    apply (mem_reducedClasses_iff hk).mpr
    exact ⟨by omega,by omega,Nat.coprime_one_left k⟩
  have hd1 : 1 < classDegree k 1 := by
    simp [classDegree]; omega
  have hpos : 0 < (∑ a ∈ reducedClasses k, D a) := Finset.sum_pos'
    (fun a ha => (hD a ha).1) ⟨1,hone,(hD 1 hone).2.1.mpr hd1⟩
  have hlim : Tendsto (fun X => ∑ a ∈ reducedClasses k, classMean k k a s X) atTop
        (𝓝 (∑ a ∈ reducedClasses k, D a)) := tendsto_finsetSum _ (fun a ha => (hD a ha).2.2)
  refine ⟨_,hpos, ?_⟩
  have hh := hlim.add (remainder_tendsto_zero hk s)
  simp only [add_zero] at hh
  exact hh.congr (fun X => (allMean_split k s X).symm)

/-- The exact requested first moment over all primes, with the ineligible ones zero. -/
theorem erdos_980_original (hE : ElliottSecondPrior) (hCh : ChebotarevRootPatternPrior)
    (hAP : APDensityPrior) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun X : ℕ => Real.log (X:ℝ) / X *
      ∑ p ∈ primesLE X, (least k p : ℝ)) atTop (𝓝 C) := by
  obtain ⟨C,hC,hl⟩ := all_primes_mean hE hCh hAP hk (s := 1) zero_lt_one (by norm_num)
  exact ⟨C,hC,hl.congr (fun X => by simp [allMean, scale, Real.rpow_one])⟩

end Erd980
