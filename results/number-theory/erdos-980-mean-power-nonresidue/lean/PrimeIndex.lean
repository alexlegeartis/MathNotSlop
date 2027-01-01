import TailFormula
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Prime.Infinite

namespace Erd980

open Finset Filter
open scoped Topology BigOperators

/-- The jth prime in zero-based indexing (2,3,...). -/
noncomputable def primeSeq (j : ℕ) : ℕ := Nat.nth Nat.Prime j

lemma primes_infinite : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime

lemma primeSeq_prime (j : ℕ) : (primeSeq j).Prime := Nat.nth_mem_of_infinite primes_infinite j

lemma primeSeq_strictMono : StrictMono primeSeq := Nat.nth_strictMono primes_infinite

lemma primeSeq_ge (j : ℕ) : j ≤ primeSeq j := primeSeq_strictMono.id_le j

noncomputable def idx (k p : ℕ) : ℕ := Nat.count Nat.Prime (least k p)

lemma primeSeq_idx_eq {k p : ℕ} (h : Nat.Prime (least k p)) : primeSeq (idx k p) = least k p := Nat.nth_count h

noncomputable def B (M a d j : ℕ) : ℝ := tailDensity M a d (fun i : Fin j => primeSeq i)

noncomputable def tailClass (k M a X j : ℕ) : Finset ℕ := (classPrimes M a X).filter (fun p => j ≤ idx k p)

noncomputable def indexMass (k M a X j : ℕ) : ℝ := mass (idx k) (classPrimes M a X) X j

/-- The first j distinct primes are all residues exactly when the least prime
nonresidue has index at least j. This uses the actual finite-field statistic. -/
lemma tailClass_eq_pattern {k M a X j : ℕ} (hk : k≠0) (hkM : k∣M) (ha : 0<a)
    (hd : 1<classDegree k a) :
    tailClass k M a X j = powerPattern M a (classDegree k a) X (fun i : Fin j => primeSeq i) (fun _=>true) := by
  classical
  ext p
  simp only [tailClass,powerPattern,mem_filter,iff_true]
  constructor
  · rintro ⟨hp,hidx⟩
    obtain ⟨_,hprime,hcl⟩ := mem_classPrimes.mp hp
    letI : Fact p.Prime := ⟨hprime⟩
    have hpL := (least_eligible hk hkM ha hcl hd).2
    have hgc := class_gcd hkM ha hcl
    have hhex := (exists_nonresidue_iff hk).mpr (hgc ▸ hd)
    refine ⟨hp,?_⟩
    intro i
    rw [← hgc,← residue_gcd hk]
    apply least_minimal hhex
    rw [← primeSeq_idx_eq hpL]
    exact primeSeq_strictMono (lt_of_lt_of_le i.isLt hidx)
  · rintro ⟨hp,hall⟩
    obtain ⟨_,hprime,hcl⟩ := mem_classPrimes.mp hp
    letI : Fact p.Prime := ⟨hprime⟩
    have hpL := (least_eligible hk hkM ha hcl hd).2
    have hgc := class_gcd hkM ha hcl
    have hhex := (exists_nonresidue_iff hk).mpr (hgc ▸ hd)
    refine ⟨hp,?_⟩
    by_contra! hidx
    have hres := hall ⟨idx k p,hidx⟩
    change Residue (classDegree k a) p (primeSeq (idx k p)) at hres
    rw [← hgc,← residue_gcd hk,primeSeq_idx_eq hpL] at hres
    exact least_nonresidue hhex hres

lemma prime_index_tail_limit (P : AlgebraPriors) {k M a : ℕ} (hk : k≠0) (hkM : k∣M)
    (hM : 2≤M) (ha : Reduced M a) (hd : 1<classDegree k a) (j : ℕ) :
    Tendsto (fun X => scale X * ((tailClass k M a X j).card:ℝ)) atTop
      (𝓝 (B M a (classDegree k a) j)) := by
  have hdM : classDegree k a ∣ M := (Nat.gcd_dvd_right _ _).trans hkM
  have hda : classDegree k a ∣ a-1 := Nat.gcd_dvd_left _ _
  have hh := exact_tail_density P hM ha hd hdM hda (fun i : Fin j => primeSeq_prime i)
    (fun i l he => Fin.ext (primeSeq_strictMono.injective he))
  exact hh.congr (fun X => by rw [tailClass_eq_pattern hk hkM ha.1 hd])

lemma tail_sdiff (k M a X j : ℕ) : tailClass k M a X j \ tailClass k M a X (j+1) =
    (classPrimes M a X).filter (fun p => idx k p=j) := by
  classical
  ext p
  simp only [tailClass,Finset.mem_sdiff,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp,hj⟩,hn⟩
    exact ⟨hp,by have h : ¬ j+1 ≤ idx k p := fun h => hn ⟨hp,h⟩; omega⟩
  · rintro ⟨hp,he⟩
    exact ⟨⟨hp,by omega⟩,fun h => by have := h.2; omega⟩

lemma tail_subset (k M a X j : ℕ) : tailClass k M a X (j+1) ⊆ tailClass k M a X j := by
  intro p hp
  simp only [tailClass,mem_filter] at hp ⊢
  exact ⟨hp.1,by omega⟩

lemma indexMass_eq_tail_sub (k M a X j : ℕ) : indexMass k M a X j =
    scale X * ((tailClass k M a X j).card:ℝ) - scale X * ((tailClass k M a X (j+1)).card:ℝ) := by
  change scale X * (((classPrimes M a X).filter (fun p => idx k p=j)).card:ℝ) = _
  rw [← tail_sdiff,Finset.card_sdiff_of_subset (tail_subset k M a X j), Nat.cast_sub (Finset.card_le_card (tail_subset k M a X j)), mul_sub]

lemma indexMass_tendsto (P : AlgebraPriors) {k M a : ℕ} (hk : k≠0) (hkM : k∣M) (hM : 2≤M)
    (ha : Reduced M a) (hd : 1<classDegree k a) (j : ℕ) : Tendsto (fun X => indexMass k M a X j) atTop
      (𝓝 (B M a (classDegree k a) j - B M a (classDegree k a) (j+1))) := by
  exact ((prime_index_tail_limit P hk hkM hM ha hd j).sub (prime_index_tail_limit P hk hkM hM ha hd (j+1))).congr
    (fun X => (indexMass_eq_tail_sub k M a X j).symm)

lemma prime_index_mass_sum {k M a X : ℕ} (hk : k≠0) (hkM : k∣M) (ha : 0<a)
    (hd : 1<classDegree k a) (w : ℕ → ℝ) :
    (∑' j, indexMass k M a X j * w (primeSeq j)) = scale X * ∑ p ∈ classPrimes M a X, w (least k p) := by
  change (∑' j, mass (idx k) (classPrimes M a X) X j * w (primeSeq j)) = _
  rw [mass_sum]
  congr 1
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,hprime,hcl⟩ := mem_classPrimes.mp hp
  letI : Fact p.Prime := ⟨hprime⟩
  rw [primeSeq_idx_eq (least_eligible hk hkM ha hcl hd).2]

end Erd980
