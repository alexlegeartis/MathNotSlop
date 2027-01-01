import Marker
import Mathlib.Data.Finset.Powerset
namespace SignedExtrema
open scoped BigOperators
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable

theorem eight_patterns : Fintype.card Pattern = 8 := by decide

theorem twentyEight_pairs : ((Finset.univ : Finset Pattern).powersetCard 2).card=28 := by
  rw [Finset.card_powersetCard,Finset.card_univ,eight_patterns]
  decide

theorem initial_le_final (n : ℕ) : initialMagnitude n ≤ finalMagnitude n := by
  unfold finalMagnitude
  have h0 : 0 < (2:ℕ)^(n+1) := by positivity
  have h : 1 ≤ (2:ℕ)^(n+1) := by omega
  simpa using Nat.mul_le_mul_right (initialMagnitude n) h

theorem word_card (n : ℕ) : Fintype.card (Word n)=n.factorial*2^n := by
  simp [Word,Fintype.card_perm]

theorem word_card_bound (n : ℕ) : Fintype.card (Word n) ≤ initialMagnitude n := by
  rw [word_card,initialMagnitude]
  calc
    _ ≤ n^n*2^n := Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)
    _ = (2*n)^n := by rw [mul_pow,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem output_coeff_bounds (S : Finset Pattern) (n j : ℕ) :
    let c := (Polynomial.eval 1 (recover S n (X : ℤ[X]))).coeff j
    0 ≤ c ∧ c ≤ (initialMagnitude n : ℤ) := by
  dsimp
  rw [recover_eq_major]
  have h := monomial_sum_coeff_bounds (wordAvoids S : Word n → Prop) major j
  have hb : (Fintype.card (Word n) : ℤ) ≤ (initialMagnitude n : ℤ) := by
    exact_mod_cast word_card_bound n
  exact ⟨h.1,h.2.trans hb⟩

theorem int_abs_bound {c : ℤ} {B : ℕ} (h : -(B : ℤ)≤c ∧ c≤B) : c.natAbs≤B := by
  by_cases hc : 0≤c
  · have h' : (c.natAbs : ℤ) ≤ (B : ℤ) := by rw [Int.natAbs_of_nonneg hc]; exact h.2
    exact_mod_cast h'
  · have h' : (c.natAbs : ℤ) ≤ (B : ℤ) := by rw [Int.ofNat_natAbs_of_nonpos (by omega)]; omega
    exact_mod_cast h'

def bitExponent (n : ℕ) : ℕ := n+2+n*((n+1).log2+2)

theorem finalMagnitude_lt_power (n : ℕ) : finalMagnitude n < 2^bitExponent n := by
  have hn : finalMagnitude n ≠ 0 := by unfold finalMagnitude initialMagnitude; positivity
  exact (Nat.log2_lt hn).mp (Nat.lt_of_succ_le (finalMagnitude_binary n))

theorem factor_coeff_bitBound (S : Finset Pattern) (n : ℕ)
    (l : List (Fin (n+1))) (hl : l.length≤n+1) (u v : ℕ) :
    (((runFactors n (X : ℤ[X]) l (boundedA S n n (X : ℤ[X]))).coeff u).coeff v).natAbs
      < 2^bitExponent n := by
  exact (int_abs_bound (factor_magnitude_le_final S n l hl u v)).trans_lt (finalMagnitude_lt_power n)

theorem table_coeff_bitBound (S : Finset Pattern) {m k n : ℕ} (hm : m≤n) (hk : k≤n)
    (t : State S m) (v : ℕ) :
    ((table S m (X : ℤ[X]) k t).coeff v).natAbs<2^bitExponent n := by
  have h := table_coeff_bounds S m k t v
  have ha : (2*(m+1))^k ≤ initialMagnitude n := by
    unfold initialMagnitude
    exact (Nat.pow_le_pow_left (by omega : 2*(m+1)≤2*(n+1)) k).trans
      (Nat.pow_le_pow_right (by omega) hk)
  have b : ((2*(m+1))^k : ℕ) ≤ finalMagnitude n := ha.trans (initial_le_final n)
  have H : ((2*(m+1))^k : ℕ) ≤ (finalMagnitude n : ℤ) := by exact_mod_cast b
  exact (int_abs_bound ⟨by omega,by omega⟩).trans_lt (finalMagnitude_lt_power n)

theorem output_coeff_bitBound (S : Finset Pattern) (n v : ℕ) :
    ((Polynomial.eval 1 (recover S n (X : ℤ[X]))).coeff v).natAbs<2^bitExponent n := by
  have h := output_coeff_bounds S n v
  have H : (initialMagnitude n : ℤ) ≤ (finalMagnitude n : ℤ) := by exact_mod_cast initial_le_final n
  exact (int_abs_bound ⟨by omega,by omega⟩).trans_lt (finalMagnitude_lt_power n)

/-- Main theorem instantiated at the actual q indeterminate. Complete for every
    two-pattern set (indeed polynomial recovery for every subset of the eight). -/
theorem cameron_killpatrick (S : Finset Pattern) (n : ℕ) (hS : S.card=2) :
    recover S n (X : ℤ[X]) = J S n (X : ℤ[X]) ∧
    Polynomial.eval 1 (recover S n (X : ℤ[X])) =
      (∑ w : Word n, if wordAvoids S w then (X : ℤ[X])^major w else 0) ∧
    (requests S).card≤2 ∧
    seriesWork S n+terminalWork S n+denominatorWork n+evalWork n≤14*(n+1)^7 ∧
    (∀ m≤n, totalStorage S n m≤11*(n+1)^4) := by
  refine ⟨recover_eq_joint S n _,recover_eq_major S n,?_,?_,?_⟩
  · exact (requests_card_le S).trans (Nat.le_of_eq hS)
  · exact all_operations_bound S n (Nat.le_of_eq hS)
  · intro m hm
    exact totalStorage_bound S hm (Nat.le_of_eq hS)

#print axioms cameron_killpatrick
#print axioms twentyEight_pairs
#print axioms factor_coeff_bitBound
#print axioms table_coeff_bitBound
#print axioms output_coeff_bitBound
end
end SignedExtrema
