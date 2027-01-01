import Moments

namespace Erd980

open Filter Finset
open scoped Topology BigOperators

noncomputable def scale (X : ℕ) : ℝ := Real.log (X:ℝ) / X

lemma scale_nonneg (X : ℕ) : 0 ≤ scale X := by
  cases X with
  | zero => simp [scale]
  | succ X => exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos X)) (by positivity)

noncomputable def primesLE (X : ℕ) : Finset ℕ := (range (X+1)).filter Nat.Prime

@[simp] lemma mem_primesLE {p X : ℕ} : p ∈ primesLE X ↔ p ≤ X ∧ p.Prime := by
  simp [primesLE, Nat.lt_succ_iff]

noncomputable def classPrimes (M a X : ℕ) : Finset ℕ := (primesLE X).filter (fun p => p % M = a)

@[simp] lemma mem_classPrimes {p M a X : ℕ} : p ∈ classPrimes M a X ↔
    p ≤ X ∧ p.Prime ∧ inClass M a p := by
  simp [classPrimes, inClass, and_assoc]

lemma classPrimes_subset (M a X : ℕ) : classPrimes M a X ⊆ primesLE X := Finset.filter_subset _ _

/-- Finite mass distribution obtained from an actual finite prime set and a statistic. -/
noncomputable def mass (v : ℕ → ℕ) (S : Finset ℕ) (X m : ℕ) : ℝ :=
  scale X * ((S.filter (fun p => v p = m)).card : ℝ)

lemma mass_nonneg (v : ℕ → ℕ) (S : Finset ℕ) (X m : ℕ) : 0 ≤ mass v S X m :=
  mul_nonneg (scale_nonneg X) (by positivity)

lemma mass_zero_outside (v : ℕ → ℕ) (S : Finset ℕ) (X m : ℕ) (hm : m ∉ S.image v) : mass v S X m = 0 := by
  have he : S.filter (fun p => v p = m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    exact hm (Finset.mem_image.mpr ⟨p,hp,he⟩)
  simp [mass, he]

lemma mass_summable (v : ℕ → ℕ) (S : Finset ℕ) (X : ℕ) (w : ℕ → ℝ) :
    Summable (fun m => mass v S X m * w m) := by
  apply summable_of_ne_finset_zero (s := S.image v)
  intro m hm
  rw [mass_zero_outside v S X m hm, zero_mul]

/-- Exact conversion of the weighted atom sum to the normalized finite prime sum. -/
lemma mass_sum (v : ℕ → ℕ) (S : Finset ℕ) (X : ℕ) (w : ℕ → ℝ) :
    (∑' m, mass v S X m * w m) = scale X * ∑ p ∈ S, w (v p) := by
  classical
  rw [tsum_eq_sum (s := S.image v) (fun m hm => by rw [mass_zero_outside v S X m hm, zero_mul])]
  simp only [mass, mul_assoc, ← Finset.mul_sum]
  congr 1
  calc
   _ = ∑ m ∈ S.image v, ∑ _p ∈ S.filter (fun p => v p = m), w m := by simp
   _ = ∑ p ∈ S, w (v p) := Finset.sum_fiberwise_of_maps_to' (fun p hp => Finset.mem_image_of_mem v hp) w

noncomputable def classMass (k M a X m : ℕ) : ℝ := mass (least k) (classPrimes M a X) X m

lemma classMass_zero_small {k M a X m : ℕ} (hk : k ≠ 0) (hkM : k ∣ M) (ha : 0 < a)
    (hd : 1 < classDegree k a) (hm : m < 2) : classMass k M a X m = 0 := by
  apply mass_zero_outside
  intro h
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  obtain ⟨_, hprime, hcl⟩ := mem_classPrimes.mp hp
  letI : Fact p.Prime := ⟨hprime⟩
  have := (least_eligible hk hkM ha hcl hd).1
  omega

lemma classMass_zero_composite {k M a X m : ℕ} (hk : k ≠ 0) (hkM : k ∣ M) (ha : 0 < a)
    (hd : 1 < classDegree k a) (hm : ¬m.Prime) : classMass k M a X m = 0 := by
  apply mass_zero_outside
  intro h
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  obtain ⟨_, hprime, hcl⟩ := mem_classPrimes.mp hp
  letI : Fact p.Prime := ⟨hprime⟩
  exact hm (he ▸ (least_eligible hk hkM ha hcl hd).2)

/-- Typed known result: the bounded second moment of Elliott's restricted function,
Acta Arithmetica 13 (1967), Theorem 1 (exponent 2). -/
def ElliottSecondPrior : Prop := ∀ d : ℕ, 1 < d → ∃ B : ℝ, 0 ≤ B ∧
  ∀ᶠ X in atTop, scale X * (∑ p ∈ primesLE X, (Elliott d p : ℝ)^2) ≤ B

lemma class_second_bound (hE : ElliottSecondPrior) {k M a : ℕ} (hk : k ≠ 0)
    (hkM : k ∣ M) (ha : 0 < a) (hd : 1 < classDegree k a) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ X in atTop, (∑' m, classMass k M a X m * (m:ℝ)^2) ≤ B := by
  obtain ⟨B,hB,hEB⟩ := hE _ hd
  refine ⟨B,hB,?_⟩
  filter_upwards [hEB] with X hX
  change (∑' m, mass (least k) (classPrimes M a X) X m * (m:ℝ)^2) ≤ B
  rw [mass_sum]
  apply le_trans _ hX
  apply mul_le_mul_of_nonneg_left _ (scale_nonneg X)
  calc
   _ = ∑ p ∈ classPrimes M a X, (Elliott (classDegree k a) p : ℝ)^2 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨_, hprime, hcl⟩ := mem_classPrimes.mp hp
      letI : Fact p.Prime := ⟨hprime⟩
      rw [elliott_reduction hk hkM ha hcl hd]
   _ ≤ _ := sum_le_sum_of_subset_of_nonneg (classPrimes_subset M a X) (fun _ _ _ => sq_nonneg _)

/-- Typed classical PNT for reduced arithmetic progressions, only used for mass conservation. -/
def APDensityPrior : Prop := ∀ M a : ℕ, 2 ≤ M → Reduced M a →
  Tendsto (fun X => scale X * ((classPrimes M a X).card : ℝ)) atTop
    (𝓝 ((Nat.totient M : ℝ)⁻¹))

end Erd980
