import ErdosOriginal
import MissingMass

open scoped BigOperators
namespace ErdosMultiplicity

theorem dZero_one_of_squarefree {n : ℕ} (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → ¬ p^2∣n) : dZero n=1 := by
  unfold dZero
  apply Finset.prod_eq_one
  intro p hp
  have H := Nat.prime_of_mem_primeFactors hp
  have hnz := Finsupp.mem_support_iff.mp (show p∈n.factorization.support from hp)
  have hlt : ¬2≤n.factorization p := fun he => h p H ((H.pow_dvd_iff_le_factorization hn.ne').2 he)
  omega

theorem dZero_two_of_mod8 {n : ℕ} (hn : 0<n) (hm : n%8=4)
    (h : ∀ p : ℕ, p.Prime → p≠2 → ¬p^2∣n) : dZero n=2 := by
  have h4 : 2^2∣n := by
    change 4∣n
    omega
  have h8 : ¬2^3∣n := by
    change ¬8∣n
    omega
  have h2 : 2≤n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').1 h4
  have h3 : ¬3≤n.factorization 2 := fun he => h8 ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').2 he)
  have hp2 : 2∈n.primeFactors := by
    change 2∈n.factorization.support
    exact Finsupp.mem_support_iff.mpr (by omega)
  unfold dZero
  rw [←Finset.mul_prod_erase _ _ hp2]
  have H : (∏ x ∈ n.primeFactors.erase 2, n.factorization x)=1 := by
    apply Finset.prod_eq_one
    intro p hp
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
    have H := Nat.prime_of_mem_primeFactors hp
    have hnz := Finsupp.mem_support_iff.mp (show p∈n.factorization.support from hp)
    have hlt : ¬2≤n.factorization p := fun he => h p H hne ((H.pow_dvd_iff_le_factorization hn.ne').2 he)
    omega
  rw [H,Nat.mul_one]
  omega

theorem collision_of_odd_square_exclusion {m : ℕ} (hm : m%8=4)
    (h : ∀ p : ℕ, p.Prime → p≠2 → ¬p^2∣m ∧ ¬p^2∣(m+1)) :
    2 ≤ (preimages (m+2)).card := by
  have hp : 0<m := by omega
  have h₂ := dZero_two_of_mod8 hp hm (fun p pp hne => (h p pp hne).1)
  have h₁ := dZero_one_of_squarefree (n:=m+1) (by omega) (by
    intro p pp
    by_cases hne : p=2
    · subst p
      change ¬4∣(m+1)
      omega
    · exact (h p pp hne).2)
  have hM : m∈preimages (m+2) := (mem_preimages _ _).2 ⟨hp,by omega⟩
  have hS : m+1∈preimages (m+2) := (mem_preimages _ _).2 ⟨by omega,by omega⟩
  exact Finset.one_lt_card.mpr ⟨m,hM,m+1,hS,by omega⟩

#print axioms collision_of_odd_square_exclusion
end ErdosMultiplicity
