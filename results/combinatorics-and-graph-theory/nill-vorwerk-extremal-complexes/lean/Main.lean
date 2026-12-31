import Construction
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Prime.Infinite

namespace NV

open Finset

/-- A finite complex on an actual finite vertex type realizing the asserted counts. -/
def Realizes (n k q : ℕ) : Prop :=
  ∃ (V : Type) (dec : DecidableEq V) (_fi : Fintype V) (Δ : Finset (Finset V)),
    @IsExtremal V dec n k Δ ∧
    (@vertices V dec Δ).card = n * q ∧ (facets Δ).card = q ^ (k+1)

/-- A finite complex with precisely the properties in Nill–Vorwerk Definition 5.4. -/
def ExistsExtremal (n k : ℕ) : Prop :=
  ∃ (V : Type) (dec : DecidableEq V) (_fi : Fintype V) (Δ : Finset (Finset V)),
    @IsExtremal V dec n k Δ

/-- The asserted construction for every finite prime-power order. Mathlib supplies the
finite field of the specified order; the actual evaluation complex is proved above. -/
theorem realizes_prime_power (p e n k : ℕ) (hp : p.Prime) (he : 0 < e)
    (hsize : n ≤ p^e) (hkn : k < n) : Realizes n k (p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  classical
  let K := GaloisField p e
  letI : Field K := inferInstanceAs (Field (GaloisField p e))
  letI : Fintype K := Fintype.ofFinite (GaloisField p e)
  letI : DecidableEq K := Classical.decEq K
  have hK : Fintype.card K = p^e := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p e (Nat.ne_of_gt he)
  obtain ⟨Δ, hΔ, hv, hf⟩ := exists_for_finite_field (K := K) hkn (hK.symm ▸ hsize)
  exact ⟨Fin n × K, inferInstance, inferInstance, Δ, hΔ, hK ▸ hv, hK ▸ hf⟩

/-- Explicit q formulation of the prime-power companion. -/
theorem nill_vorwerk_prime_power (n k q : ℕ)
    (hq : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ q = p^e)
    (hsize : n ≤ q) (hkn : k < n) : Realizes n k q := by
  obtain ⟨p, e, hp, he, rfl⟩ := hq
  exact realizes_prime_power p e n k hp he hsize hkn

/-- Full affirmative answer to Question 5.7, including n=1,k=0. -/
theorem nill_vorwerk_question_5_7 (n k : ℕ) (hkn : k < n) : ExistsExtremal n k := by
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes n
  have h := realizes_prime_power p 1 n k hp Nat.zero_lt_one (by simpa using hpge) hkn
  obtain ⟨V, d, fi, Δ, hΔ, _, _⟩ := h
  exact ⟨V, d, fi, Δ, hΔ⟩

/-- Explicit edge case of the original question. -/
theorem dimension_zero_case : ExistsExtremal 1 0 := nill_vorwerk_question_5_7 1 0 (by decide)

#print axioms nill_vorwerk_question_5_7
#print axioms nill_vorwerk_prime_power
#print axioms realizes_prime_power
#print axioms exact_intersection
#print axioms evaluation_extremal
#print axioms evaluation_vertex_count
#print axioms evaluation_facet_count
#print axioms dimension_zero_case

end NV
