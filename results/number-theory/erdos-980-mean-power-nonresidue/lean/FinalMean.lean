import GeometricBound

namespace Erd980

open Finset Filter
open scoped Topology BigOperators

noncomputable def exactClassConstant (k M a : ℕ) (s : ℝ) : ℝ :=
  if 1<classDegree k a then explicitConstant M a (classDegree k a) s else 0

/-- Full fixed-class statement with the prescribed exact series (rather than an
existential constant), also including the ineligible zero classes. -/
theorem exact_every_class_mean (P : AlgebraPriors) (hE : ElliottSecondPrior) (hAP : APDensityPrior)
    {k M a : ℕ} (hk : k≠0) (hkM : k∣M) (hM : 2≤M) (ha : Reduced M a)
    (s : ℝ) (hs : 0<s) (hs2 : s<2) :
    0 ≤ exactClassConstant k M a s ∧ (0<exactClassConstant k M a s ↔ 1<classDegree k a) ∧
      Tendsto (classMean k M a s) atTop (𝓝 (exactClassConstant k M a s)) := by
  unfold exactClassConstant
  split
  · rename_i h
    obtain ⟨_,hpos,hl⟩ := exact_class_mean P hE hAP hk hkM hM ha h s hs hs2
    exact ⟨hpos.le,by simp [hpos,h],hl⟩
  · rename_i h
    have hp : 0<classDegree k a := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hk)
    have he : classDegree k a=1 := by omega
    exact ⟨le_rfl,by simp [h],tendsto_const_nhds.congr (fun X => (ineligible_class_mean hk hkM ha.1 he hs X).symm)⟩

noncomputable def exactTotalConstant (k : ℕ) (s : ℝ) : ℝ := ∑ a ∈ reducedClasses k, exactClassConstant k k a s

/-- All-class aggregate with the explicit positive constant, all 0<s<2. -/
theorem exact_all_primes_mean (P : AlgebraPriors) (hE : ElliottSecondPrior) (hAP : APDensityPrior)
    {k : ℕ} (hk : 2≤k) (s : ℝ) (hs : 0<s) (hs2 : s<2) :
    0 < exactTotalConstant k s ∧ Tendsto (allMean k s) atTop (𝓝 (exactTotalConstant k s)) := by
  have hC (a : ℕ) (ha : a ∈ reducedClasses k) := exact_every_class_mean P hE hAP (by omega : k≠0)
    (dvd_refl k) hk ((mem_reducedClasses_iff hk).mp ha) s hs hs2
  refine ⟨?_,?_⟩
  · apply Finset.sum_pos' (fun a ha => (hC a ha).1)
    have hone : 1 ∈ reducedClasses k := (mem_reducedClasses_iff hk).mpr ⟨by omega,by omega,Nat.coprime_one_left k⟩
    exact ⟨1,hone,(hC 1 hone).2.1.mpr (by simp [classDegree]; omega)⟩
  · have hl : Tendsto (fun X => ∑ a ∈ reducedClasses k, classMean k k a s X) atTop (𝓝 (exactTotalConstant k s)) :=
      tendsto_finsetSum _ (fun a ha => (hC a ha).2.2)
    have hh := hl.add (remainder_tendsto_zero hk s)
    simp only [add_zero] at hh
    exact hh.congr (fun X => (allMean_split k s X).symm)

/-- Erdős's original first-moment assertion, with the exact positive constant. -/
theorem erdos_980_explicit (P : AlgebraPriors) (hE : ElliottSecondPrior) (hAP : APDensityPrior)
    {k : ℕ} (hk : 2≤k) : 0<exactTotalConstant k 1 ∧
    Tendsto (fun X : ℕ => Real.log (X:ℝ) / X * ∑ p ∈ primesLE X, (least k p:ℝ)) atTop
      (𝓝 (exactTotalConstant k 1)) := by
  obtain ⟨hpos,h⟩ := exact_all_primes_mean P hE hAP hk 1 zero_lt_one (by norm_num)
  exact ⟨hpos,h.congr (fun X => by simp [allMean,scale,Real.rpow_one])⟩

/-- The probability coefficients telescope to the exact class density. -/
lemma sum_B_coefficients (P : AlgebraPriors) (hAP : APDensityPrior) {k M a : ℕ}
    (hk : k≠0) (hkM : k∣M) (hM : 2≤M) (ha : Reduced M a) (hd : 1<classDegree k a) :
    HasSum (fun j => B M a (classDegree k a) j-B M a (classDegree k a) (j+1)) ((Nat.totient M:ℝ)⁻¹) := by
  have hB0 := (B_coefficients P hAP hk hkM hM ha hd).1
  have hn := (B_coefficients P hAP hk hkM hM ha hd).2
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).mpr
  have ht := (tendsto_const_nhds (x := B M a (classDegree k a) 0) : Tendsto (fun _ : ℕ => B M a (classDegree k a) 0) atTop (𝓝 (B M a (classDegree k a) 0))).sub (B_tendsto_zero (a:=a) (by omega : M≠0) hd)
  rw [hB0,sub_zero] at ht
  exact ht.congr (fun N => by
    rw [← hB0]
    change B M a (classDegree k a) 0 - B M a (classDegree k a) N = _
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,← ih]; ring)

end Erd980
