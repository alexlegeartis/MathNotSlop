import Dictionary
import Mathlib.Data.Nat.Log
open Finset
open scoped BigOperators
namespace Erdos945

theorem small_pattern {k i p : ℕ} (hi : 1  ≤  i) (hik : i  ≤  k) (pp : p.Prime) :
    let E := Nat.log p k + 1
    let e := i.factorization p
    e + 1  ≤  E ∧ (0+i) ≡ i [MOD p^(e+1)] ∧ p^e ∣ i ∧ ¬ p^(e+1) ∣ i := by
  dsimp
  have hip : i ≠ 0 := by omega
  have hd := (pp.pow_dvd_iff_le_factorization hip).2 (Nat.le_refl (i.factorization p))
  have hlog := Nat.le_log_of_pow_le pp.one_lt ((Nat.le_of_dvd (by omega) hd).trans hik)
  exact ⟨by omega, by simpa only [zero_add] using (Nat.ModEq.refl i), hd, fun h => by
    have := (pp.pow_dvd_iff_le_factorization hip).1 h
    omega⟩

def large_residue (p j q : ℕ) := p^q-j+p^(q-1)

theorem large_pattern {k i p j q : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (pk : k < p) (pp : p.Prime) (hq : 2 ≤ q) :
    let a := large_residue p j q
    let e := if i=j then q-1 else 0
    let r := if i=j then p^(q-1) else a+i
    e+1 ≤ q ∧ (a+i) ≡ r [MOD p^(e+1)] ∧ p^e ∣ r ∧ ¬ p^(e+1) ∣ r := by
  have hq' : q-1+1=q := by omega
  have hd : p ∣ p^q := dvd_pow_self p (by omega)
  have he : p ∣ p^(q-1) := dvd_pow_self p (by omega)
  have hpq : p ≤ p^q := Nat.le_of_dvd (pow_pos pp.pos _) hd
  have heq : large_residue p j q+j=p^q+p^(q-1) := by
    unfold large_residue
    omega
  by_cases h : i=j
  · subst i
    simp only [if_true, hq', le_refl, true_and, dvd_refl]
    constructor
    · rw [heq]
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.2 (dvd_rfl : p^q ∣ p^q)).add_right (p^(q-1))
    · intro hd'
      have hn := (pp.pow_dvd_iff_le_factorization (pow_ne_zero _ pp.ne_zero)).1 hd'
      simp only [pp.factorization_pow, Finsupp.single_eq_same] at hn
      omega
  · simp only [if_neg h, zero_add, pow_zero, pow_one, Nat.one_dvd, Nat.ModEq.refl, true_and]
    refine ⟨by omega, ?_⟩
    intro hpai
    have hpaj : p ∣ large_residue p j q+j := heq ▸ Nat.dvd_add hd he
    have hmod := Nat.ModEq.add_left_cancel' (large_residue p j q)
      ((Nat.modEq_zero_iff_dvd.2 hpai).trans (Nat.modEq_zero_iff_dvd.2 hpaj).symm)
    have h_eq := hmod.eq_of_lt_of_lt (by omega) (by omega)
    exact h h_eq


theorem block_from_odd_labels
    (k : ℕ) (hk : 0 < k) (Q : Finset ℕ) (j w : ℕ → ℕ)
    (Qprime : ∀ p ∈ Q, p.Prime) (Qlarge : ∀ p ∈ Q, 16*k < p)
    (jok : ∀ p ∈ Q, j p ∈ Icc 1 k)
    (wok : ∀ p ∈ Q, 2 ≤ w p ∧ ¬2 ∣ w p)
    (hlabel : Set.InjOn (fun i => oddPart i.divisors.card *
        ∏ p ∈ Q.filter (fun p => j p = i), w p) (Icc 1 k : Finset ℕ)) :
    let S := (range (16*k+1)).filter Nat.Prime
    let M := (∏ p ∈ S, p^(Nat.log p k+1))*(∏ p ∈ Q, p^(w p))
    ∃ n : ℕ, n+k ≤ M*(100*k^2*M)+k ∧
      Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ) := by
  let S := (range (16*k+1)).filter Nat.Prime
  let P := S ∪ Q
  have hc : ∀ p, p ∈ S ↔ p ≤ 16*k ∧ p.Prime := by
    intro p
    simp [S]
  have hdis : Disjoint S Q := disjoint_left.2 fun p hp hQ => by
    have := (hc p).1 hp
    have := Qlarge p hQ
    omega
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases mem_union.1 hp with h|h
    · exact ((hc p).1 h).2
    · exact Qprime p h
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ 16*k → p ∈ P := by
    intro p h₁ h₂
    exact mem_union_left _ ((hc p).2 ⟨h₂,h₁⟩)
  let E (p : ℕ) := if p ∈ S then Nat.log p k+1 else w p
  let a (p : ℕ) := if p ∈ S then 0 else large_residue p (j p) (w p)
  let e (i p : ℕ) := if p ∈ S then i.factorization p else if i=j p then w p-1 else 0
  let r (i p : ℕ) := if p ∈ S then i else if i=j p then p^(w p-1) else a p+i
  have hval (i : ℕ) (hi : i ∈ Icc 1 k) (p : ℕ) (hp : p ∈ P) :
      e i p+1 ≤ E p ∧ (a p+i) ≡ r i p [MOD p^(e i p+1)] ∧
        p^(e i p) ∣ r i p ∧ ¬ p^(e i p+1) ∣ r i p := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.1 hi
    by_cases h : p∈S
    · simpa only [e, E, a, r, if_pos h] using small_pattern h₁ h₂ (hprime p hp)
    · have hQ : p∈Q := (mem_union.1 hp).resolve_left h
      obtain ⟨h₃,h₄⟩ := mem_Icc.1 (jok p hQ)
      have := Qlarge p hQ
      simpa only [e,E,a,r,if_neg h] using
        large_pattern h₁ h₂ h₃ h₄ (show k<p by omega) (hprime p hp) (wok p hQ).1
  have hS (i : ℕ) (hi : i ∈ Icc 1 k) :
      ∏ p ∈ S, oddPart (e i p+1) = oddPart i.divisors.card := by
    have hpos : 0 < i := (mem_Icc.1 hi).1
    have htail : ∀ p ∈ i.primeFactors, p ∉ S → i.factorization p ≤ 1 := by
      intro p hp hn
      have h := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hp)
      exact False.elim (hn ((hc p).2 ⟨by have := (mem_Icc.1 hi).2; omega,
        Nat.prime_of_mem_primeFactors hp⟩))
    rw [oddPart_divisors i hpos S htail]
    exact prod_congr rfl (fun p hp => by simp only [e,if_pos hp])
  have hQ (i : ℕ) : ∏ p ∈ Q, oddPart (e i p+1) =
      ∏ p ∈ Q.filter (fun p => j p = i), w p := by
    rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    have hn : p ∉ S := fun h => (disjoint_left.1 hdis) h hp
    by_cases h : i=j p
    · have hq : w p - 1 + 1 = w p := by have := (wok p hp).1; omega
      simp only [e, if_neg hn, if_pos h, if_pos h.symm, hq]
      exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2
        (Or.inr (wok p hp).2)
    · simp [e,hn,h,Ne.symm h,oddPart]
  have hlabels : Set.InjOn (fun i => ∏ p ∈ P, oddPart (e i p+1)) (Icc 1 k : Finset ℕ) := by
    intro x hx y hy he
    change (∏ p ∈ S ∪ Q, oddPart (e x p+1)) = (∏ p ∈ S ∪ Q, oddPart (e y p+1)) at he
    rw [prod_union hdis, prod_union hdis, hS x hx, hS y hy, hQ, hQ] at he
    exact hlabel hx hy he
  have hM : (∏ p ∈ P, p^(E p)) =
      (∏ p ∈ S, p^(Nat.log p k+1))*(∏ p ∈ Q, p^(w p)) := by
    rw [prod_union hdis]
    congr 1
    · exact prod_congr rfl (fun p hp => by simp [E,hp])
    · exact prod_congr rfl (fun p hp => by
        have hn : p∉S := fun h => disjoint_left.1 hdis h hp
        simp [E,hn])
  simpa only [hM] using block_from_residues k hk P hprime hsmall E a e r hval hlabels

#print axioms block_from_odd_labels
end Erdos945
