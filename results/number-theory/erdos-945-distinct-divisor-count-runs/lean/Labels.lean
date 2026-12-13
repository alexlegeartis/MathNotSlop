import Sieve
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open Finset
open scoped BigOperators
namespace Erdos945

abbrev oddPart (n : ℕ) := ordCompl[2] n

theorem oddPart_prod {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℕ) :
    oddPart (∏ x ∈ P, f x) = ∏ x ∈ P, oddPart (f x) := by
  induction P using Finset.induction_on with
  | empty => simp [oddPart]
  | insert p P hp ih => rw [prod_insert hp, prod_insert hp, oddPart, Nat.ordCompl_mul]; exact congrArg (oddPart (f p)*·) ih

theorem oddPart_divisors (n : ℕ) (hn : 0 < n) (P : Finset ℕ)
    (htail : ∀ p ∈ n.primeFactors, p ∉ P → n.factorization p ≤ 1) :
    oddPart n.divisors.card = ∏ p ∈ P, oddPart (n.factorization p + 1) := by
  rw [Nat.card_divisors hn.ne', oddPart_prod]
  let f (p : ℕ) := oddPart (n.factorization p + 1)
  have he : ∏ p ∈ n.primeFactors, f p = ∏ p ∈ n.primeFactors ∪ P, f p := by
    apply prod_subset subset_union_left
    intro p _ hp
    have hz : n.factorization p = 0 := by
      exact Finsupp.notMem_support_iff.mp (by simpa using hp)
    simp [f, hz, oddPart]
  have hi : ∏ p ∈ P, f p = ∏ p ∈ n.primeFactors ∪ P, f p := by
    apply prod_subset subset_union_right
    intro p hp hP
    have hn' : p ∈ n.primeFactors := (mem_union.1 hp).resolve_right hP
    have hh := htail p hn' hP
    obtain h|h : n.factorization p = 0 ∨ n.factorization p = 1 := by omega
    · simp [f, h, oddPart]
    · have h2 := Nat.ordCompl_self_pow (k := 1) Nat.prime_two
      simpa [f, h, oddPart] using h2
  exact he.trans hi.symm

theorem exactVal_of_modEq {n r p e : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hc : n ≡ r [MOD p^(e+1)]) (hd : p^e ∣ r) (hnd : ¬ p^(e+1) ∣ r) :
    n.factorization p = e := by
  have ht : p^(e+1) ∣ n ↔ p^(e+1) ∣ r := by
    simp only [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => hc.symm.trans h, fun h => hc.trans h⟩
  have he : p^e ∣ n := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact (hc.of_dvd (by simp [pow_succ])).trans (Nat.modEq_zero_iff_dvd.2 hd)
  have hl := (hp.pow_dvd_iff_le_factorization hn.ne').1 he
  have hu : ¬ e+1 ≤ n.factorization p := fun h =>
    hnd (ht.1 ((hp.pow_dvd_iff_le_factorization hn.ne').2 h))
  omega

theorem block_from_residues (k : ℕ) (hk : 0 < k) (P : Finset ℕ)
    (prime : ∀ p ∈ P, Nat.Prime p)
    (small : ∀ p : ℕ, Nat.Prime p → p ≤ 16*k → p ∈ P)
    (E a : ℕ → ℕ)
    (e r : ℕ → ℕ → ℕ)
    (val : ∀ i ∈ Icc 1 k, ∀ p ∈ P,
      e i p + 1 ≤ E p ∧ (a p+i) ≡ r i p [MOD p^(e i p+1)] ∧
        p^(e i p) ∣ r i p ∧ ¬ p^(e i p+1) ∣ r i p)
    (labels : Set.InjOn (fun i => ∏ p ∈ P, oddPart (e i p+1)) (Icc 1 k : Finset ℕ)) :
    let M := ∏ p ∈ P, p^(E p)
    ∃ n : ℕ, n+k ≤ M*(100*k^2*M)+k ∧
      Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ) := by
  let s (p : ℕ) := p^(E p)
  let M := ∏ p ∈ P, s p
  have hnz : ∀ p ∈ P, s p ≠ 0 := fun p hp => pow_ne_zero _ (prime p hp).ne_zero
  have hM : 0 < M := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr hnz)
  have hc : Set.Pairwise (P : Set ℕ) (fun p q => Nat.Coprime (s p) (s q)) := by
    intro p hp q hq hpq
    exact ((prime p hp).coprime_iff_not_dvd.2 (fun hd =>
      hpq ((Nat.prime_dvd_prime_iff_eq (prime p hp) (prime q hq)).1 hd))).pow _ _
  let A := Nat.chineseRemainderOfFinset a s P hnz hc
  have hA : (A:ℕ) < M := Nat.chineseRemainderOfFinset_lt_prod a s hnz hc
  obtain ⟨t, ht, hgood⟩ := square_free_translate A M k hk hM hA
  let n := (A:ℕ)+t*M
  have hn : n < M*(100*k^2*M) := by
    have h := Nat.mul_le_mul_right M (show t+1≤100*k^2*M by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_comm M] at *
    change (A:ℕ)+t*M < (100*k^2*M)*M
    omega
  refine ⟨n, Nat.add_le_add_right hn.le k, ?_⟩
  have hlabels : ∀ i ∈ Icc 1 k, oddPart ((n+i).divisors.card) =
      ∏ p ∈ P, oddPart (e i p+1) := by
    intro i hi
    have hi' := mem_Icc.1 hi
    have hni : 0 < n+i := by omega
    rw [oddPart_divisors (n+i) hni P]
    · apply prod_congr rfl
      intro p hp
      obtain ⟨hv, hv', hd, hnd⟩ := val i hi p hp
      have hsp : s p ∣ M := Finset.dvd_prod_of_mem s hp
      have hm : t*M ≡ 0 [MOD s p] :=
        Nat.modEq_zero_iff_dvd.2 (hsp.trans (dvd_mul_left M t))
      have ha' : n+i ≡ a p+i [MOD s p] := by
        simpa [n] using ((A.property p hp).add hm).add_right i
      have hmod : p^(e i p+1) ∣ s p := pow_dvd_pow p hv
      rw [exactVal_of_modEq hni (prime p hp) ((ha'.of_dvd hmod).trans hv') hd hnd]
    · intro p hp hpP
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hw : 16*k < p := by
        by_contra! h
        exact hpP (small p hp' h)
      have hc' : (p^2).Coprime M := by
        apply Nat.coprime_prod_right_iff.2
        intro q hq
        have hne : p ≠ q := fun h => hpP (h ▸ hq)
        exact ((hp'.coprime_iff_not_dvd.2 (fun hd =>
          hne ((Nat.prime_dvd_prime_iff_eq hp' (prime q hq)).1 hd))).pow _ _)
      have hg := hgood i p hi'.1 hi'.2 hw hc'.symm
      by_contra! h
      exact hg ((hp'.pow_dvd_iff_le_factorization hni.ne').2 (by omega))
  intro i hi j hj he
  exact labels hi hj ((hlabels i hi).symm.trans ((congrArg oddPart he).trans (hlabels j hj)))

#print axioms block_from_residues
end Erdos945
