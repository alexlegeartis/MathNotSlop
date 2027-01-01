import Uniform
import Maximum
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
variable (U : ℕ→ℝ→Measure (Config d))
def Increasing (E : Set (Config d)) : Prop := ∀ ⦃S T⦄, S⊆T → S∈E → T∈E
lemma cycle_increasing (s : ℝ) (m : ℕ) (ell : ℝ) : Increasing (CEvent d s m ell) := by
  intro S T hst hS
  exact cycle_mono hS (inter_subset_inter_left _ hst) le_rfl
lemma max_increasing (s a : ℝ) (m : ℕ) : Increasing (MaxEvent d s a m) := by
  intro S T hst hS
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hS
  exact Set.mem_iUnion.mpr ⟨j,cycle_increasing s _ _ hst hj⟩
/-- Ordinary Poissonization coupling: iid locations, a fixed sample of n, and
    an independent Poisson number of those same locations. A rate k^d Poisson
    configuration in Cube s is the dilation by 1/k of a unit-rate restriction.
    Count Chebyshev bounds the failure of the required inclusion. -/
structure PairWitness (n : ℕ) (s k : ℝ) (lower : Bool) where
  joint : Measure (Config d × Config d)
  prob : IsProbabilityMeasure joint
  good : Set (Config d × Config d)
  good_meas : MeasurableSet good
  ordered : ∀ z∈good, if lower then z.2⊆z.1 else z.1⊆z.2
  uniform : ∀ E : Set (Config d), MeasurableSet E → joint.real (Prod.fst ⁻¹' E)=(U n s).real E
  poisson : ∀ E : Set (Config d), MeasurableSet E →
    joint.real (Prod.snd ⁻¹' E)=μ.real ((scaledRestrict k s) ⁻¹' E)
  bad_bound : joint.real goodᶜ ≤ k^d*(n:ℝ)/((n:ℝ)-k^d*(n:ℝ))^2
def PairData : Prop := ∀ (n : ℕ) (s k : ℝ), 0<n → 0<s → s^d=(n:ℝ) → 0<k →
  (k<1 → Nonempty (PairWitness μ U n s k true)) ∧ (1<k → Nonempty (PairWitness μ U n s k false))
def err (d n : ℕ) (k : ℝ) := k^d*(n:ℝ)/((n:ℝ)-k^d*(n:ℝ))^2
lemma pair_lower {n : ℕ} {s k : ℝ} (p : PairWitness μ U n s k true)
    {E : Set (Config d)} (hE : MeasurableSet E) (hinc : Increasing E) :
    μ.real ((scaledRestrict k s) ⁻¹' E)-err d n k ≤ (U n s).real E := by
  letI : IsProbabilityMeasure p.joint := p.prob
  have hsub : Prod.snd ⁻¹' E ⊆ (Prod.fst ⁻¹' E)∪p.goodᶜ := by
    intro z hz
    by_cases h : z∈p.good
    · left
      exact hinc (by simpa using p.ordered z h) hz
    · exact Or.inr h
  have H := (measureReal_mono (μ:=p.joint) hsub).trans (measureReal_union_le _ _)
  rw [p.uniform E hE,p.poisson E hE] at H
  unfold err
  linarith [p.bad_bound]
lemma pair_upper {n : ℕ} {s k : ℝ} (p : PairWitness μ U n s k false)
    {E : Set (Config d)} (hE : MeasurableSet E) (hinc : Increasing E) :
    (U n s).real E≤μ.real ((scaledRestrict k s) ⁻¹' E)+err d n k := by
  letI : IsProbabilityMeasure p.joint := p.prob
  have hsub : Prod.fst ⁻¹' E ⊆ (Prod.snd ⁻¹' E)∪p.goodᶜ := by
    intro z hz
    by_cases h : z∈p.good
    · left
      exact hinc (by simpa using p.ordered z h) hz
    · exact Or.inr h
  have H := (measureReal_mono (μ:=p.joint) hsub).trans (measureReal_union_le _ _)
  rw [p.uniform E hE,p.poisson E hE] at H
  unfold err
  linarith [p.bad_bound]
def binP (n m : ℕ) (a : ℝ) := (U n (rootSide d n)).real (CEvent d (rootSide d n) m (a*m))
def binMaxP (n m : ℕ) (a : ℝ) := (U n (rootSide d n)).real (MaxEvent d (rootSide d n) a m)
lemma scaled_restrict_max {k s : ℝ} (hk : 0<k) (m : ℕ) (a : ℝ) :
    scaledRestrict k s ⁻¹' MaxEvent d s a m=MaxEvent d (k*s) (k*a) m := by
  unfold MaxEvent
  rw [Set.preimage_iUnion]
  simp_rw [scaled_restrict_event hk]
  simp only [mul_assoc]
lemma bin_upper (hPPP : PPPBasic μ) (hPair : PairData μ U) (hd : 1≤d)
    {n : ℕ} (hn : 0<n) {k : ℝ} (hk : 1<k) (m : ℕ) (a : ℝ) :
    binP U n m a≤tourP μ (k*rootSide d n) m (k*a)+err d n k := by
  have hs : 0<rootSide d n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨p⟩ := (hPair n _ k hn hs (rootSide_pow hd (Nat.cast_nonneg _)) (zero_lt_one.trans hk)).2 hk
  have H := pair_upper μ U p (hPPP.cycle_meas (rootSide d n) m (a*m)) (cycle_increasing _ _ _)
  rw [scaled_restrict_event (zero_lt_one.trans hk)] at H
  simpa only [binP,tourP,mul_assoc] using H
lemma bin_lower (hPPP : PPPBasic μ) (hPair : PairData μ U) (hd : 1≤d)
    {n : ℕ} (hn : 0<n) {k : ℝ} (hk : 0<k) (hk' : k<1) (m : ℕ) (a : ℝ) :
    tourP μ (k*rootSide d n) m (k*a)-err d n k≤binP U n m a := by
  have hs : 0<rootSide d n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨p⟩ := (hPair n _ k hn hs (rootSide_pow hd (Nat.cast_nonneg _)) hk).1 hk'
  have H := pair_lower μ U p (hPPP.cycle_meas (rootSide d n) m (a*m)) (cycle_increasing _ _ _)
  rw [scaled_restrict_event hk] at H
  simpa only [binP,tourP,mul_assoc] using H
lemma binmax_upper (hPPP : PPPBasic μ) (hPair : PairData μ U) (hd : 1≤d)
    {n : ℕ} (hn : 0<n) {k : ℝ} (hk : 1<k) (m : ℕ) (a : ℝ) :
    binMaxP U n m a≤maxP μ (k*rootSide d n) (k*a) m+err d n k := by
  have hs : 0<rootSide d n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨p⟩ := (hPair n _ k hn hs (rootSide_pow hd (Nat.cast_nonneg _)) (zero_lt_one.trans hk)).2 hk
  have H := pair_upper μ U p (max_meas μ hPPP (rootSide d n) a m) (max_increasing (rootSide d n) a m)
  rw [scaled_restrict_max (zero_lt_one.trans hk)] at H
  exact H
lemma binmax_lower (hPPP : PPPBasic μ) (hPair : PairData μ U) (hd : 1≤d)
    {n : ℕ} (hn : 0<n) {k : ℝ} (hk : 0<k) (hk' : k<1) (m : ℕ) (a : ℝ) :
    maxP μ (k*rootSide d n) (k*a) m-err d n k≤binMaxP U n m a := by
  have hs : 0<rootSide d n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨p⟩ := (hPair n _ k hn hs (rootSide_pow hd (Nat.cast_nonneg _)) hk).1 hk'
  have H := pair_lower μ U p (max_meas μ hPPP (rootSide d n) a m) (max_increasing (rootSide d n) a m)
  rw [scaled_restrict_max hk] at H
  exact H
end
end AK
