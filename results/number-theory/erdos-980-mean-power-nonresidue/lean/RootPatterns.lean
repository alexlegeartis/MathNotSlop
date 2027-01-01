import MassData
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Erd980

open Polynomial Filter Finset
open scoped Topology BigOperators

/-- General root predicate for a monic integral polynomial at a prime. -/
def HasRootMod (p : ℕ) (f : ℤ[X]) : Prop :=
  ∃ x : ZMod p, f.eval₂ (Int.castRingHom (ZMod p)) x = 0

noncomputable def rootPatternPrimes (M a X : ℕ) (yes no : Finset ℤ[X]) : Finset ℕ := by
  classical
  exact (classPrimes M a X).filter (fun p => (∀ f ∈ yes, HasRootMod p f) ∧ (∀ f ∈ no, ¬HasRootMod p f))

@[simp] lemma mem_rootPatternPrimes (M a X p : ℕ) (yes no : Finset ℤ[X]) :
    p ∈ rootPatternPrimes M a X yes no ↔
    p ∈ classPrimes M a X ∧ (∀ f ∈ yes, HasRootMod p f) ∧ (∀ f ∈ no, ¬HasRootMod p f) := by
  classical
  simp only [rootPatternPrimes, Finset.mem_filter]

/-- Independently classical fixed-root-pattern existence corollary of ordinary
Chebotarev: take the compositum of the splitting fields and the Mth cyclotomic
field; root membership is the Frobenius fixed-root property outside finitely
many primes. This is general for arbitrary fixed monic integral polynomials;
it does not give the new density calculation for power residues. -/
def ChebotarevRootPatternPrior : Prop :=
  ∀ M a : ℕ, 2 ≤ M → Reduced M a → ∀ yes no : Finset ℤ[X],
    (∀ f ∈ yes, f.Monic) → (∀ f ∈ no, f.Monic) → ∃ D : ℝ,
      Tendsto (fun X => scale X * ((rootPatternPrimes M a X yes no).card : ℝ)) atTop (𝓝 D)

noncomputable def powerPoly (d m : ℕ) : ℤ[X] := X^d - C (m : ℤ)

lemma powerPoly_monic (d m : ℕ) (hd : d ≠ 0) : (powerPoly d m).Monic := by
  exact monic_X_pow_sub_C _ hd

@[simp] lemma root_power_iff (d p m : ℕ) : HasRootMod p (powerPoly d m) ↔ Residue d p m := by
  simp only [HasRootMod, powerPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
    map_natCast, eval₂_natCast, sub_eq_zero, Residue]

lemma least_eq_iff {k p m : ℕ} (h : ∃ n, ¬Residue k p n) :
    least k p = m ↔ ¬Residue k p m ∧ ∀ j < m, Residue k p j := by
  constructor
  · intro hm
    exact ⟨hm ▸ least_nonresidue h, fun j hj => least_minimal h (hm.symm ▸ hj)⟩
  · rintro ⟨hm,hmin⟩
    have hle : least k p ≤ m := by
      classical
      rw [least, dif_pos h]
      exact Nat.find_min' h hm
    by_contra he
    exact least_nonresidue h (hmin _ (lt_of_le_of_ne hle he))

/-- Atom event exactly a particular fixed polynomial-root pattern, via the actual least statistic. -/
lemma class_atom_eq_root_pattern {k M a X m : ℕ} (hk : k ≠ 0) (hkM : k ∣ M)
    (ha : 0 < a) (hd : 1 < classDegree k a) :
    (classPrimes M a X).filter (fun p => least k p = m) =
      rootPatternPrimes M a X ((range m).image (powerPoly (classDegree k a)))
        {powerPoly (classDegree k a) m} := by
  classical
  ext p
  simp only [Finset.mem_filter, mem_rootPatternPrimes, Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨_,hprime,hcl⟩ := mem_classPrimes.mp hp
    letI : Fact p.Prime := ⟨hprime⟩
    have hgc := least_in_class hk hkM ha hcl
    have hpos : ∃ n, ¬Residue (classDegree k a) p n := by
      have he := (least_eligible hk hkM ha hcl hd).1
      rw [hgc] at he
      by_contra hn
      have hz := least_zero_of_all_residue (not_exists.mp hn |> fun h n => not_not.mp (h n))
      omega
    obtain ⟨hno,hyes⟩ := (least_eq_iff hpos).mp (hgc.symm.trans hm)
    refine ⟨hp, ?_, (not_congr (root_power_iff _ _ _)).mpr hno⟩
    intro f hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    exact (root_power_iff _ _ _).mpr (hyes _ (Finset.mem_range.mp hj))
  · rintro ⟨hp,hyes,hno⟩
    obtain ⟨_,hprime,hcl⟩ := mem_classPrimes.mp hp
    letI : Fact p.Prime := ⟨hprime⟩
    have hnm := (not_congr (root_power_iff _ _ _)).mp hno
    refine ⟨hp, (least_in_class hk hkM ha hcl).trans ((least_eq_iff ⟨m,hnm⟩).mpr ⟨hnm,?_⟩)⟩
    intro j hj
    exact (root_power_iff _ _ _).mp (hyes _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))

/-- Establish actual atom limits from generic Chebotarev, not by assuming a limit
for the least-nonresidue statistic. -/
lemma class_atom_density (hCh : ChebotarevRootPatternPrior) {k M a : ℕ}
    (hk : k ≠ 0) (hkM : k ∣ M) (hM : 2 ≤ M) (ha : Reduced M a)
    (hd : 1 < classDegree k a) (m : ℕ) :
    ∃ D : ℝ, Tendsto (fun X => classMass k M a X m) atTop (𝓝 D) := by
  have hd0 : classDegree k a ≠ 0 := by omega
  obtain ⟨D,hD⟩ := hCh M a hM ha ((range m).image (powerPoly (classDegree k a)))
      {powerPoly (classDegree k a) m} (by
        intro f hf
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
        exact powerPoly_monic _ _ hd0) (by
        intro f hf
        have he := Finset.mem_singleton.mp hf
        rw [he]
        exact powerPoly_monic _ _ hd0)
  refine ⟨D, hD.congr (fun X => ?_)⟩
  change scale X * ((rootPatternPrimes _ _ _ _ _).card : ℝ) = scale X * (((classPrimes M a X).filter (fun p => least k p = m)).card : ℝ)
  rw [class_atom_eq_root_pattern hk hkM ha.1 hd]

end Erd980
