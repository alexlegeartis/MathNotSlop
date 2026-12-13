import PositiveCRT

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem powerful_divisors_of_same_large_exponents {m n d : ℕ} (hm : 0<m) (hn : 0<n)
    (hd : Powerful d)
    (h : ∀ p, max 1 (m.factorization p)=max 1 (n.factorization p)) :
    d∣m ↔ d∣n := by
  have hd0 := powerful_pos hd
  rw [←Nat.factorization_le_iff_dvd hd0.ne' hm.ne',←Nat.factorization_le_iff_dvd hd0.ne' hn.ne']
  have hz := (powerful_iff_no_one hd0).1 hd
  constructor
  · intro hm' p
    have H := h p
    have J := hm' p
    have Z := hz p
    omega
  · intro hn' p
    have H := h p
    have J := hn' p
    have Z := hz p
    omega

theorem exact_cut_from_powerful_profile (D n m : ℕ) (hm : 0<m) (hmD : m≤D)
    (he : ∀ d, Powerful d → (d∣D.factorial.gcd n ↔ d∣m)) :
    divisorProfile D n=dZero m := by
  rw [←show divisorProfile m m=dZero m from divisorProfile_product m hm]
  unfold divisorProfile
  congr 1
  ext d
  constructor
  · intro hd
    obtain ⟨hb,hp,hdiv⟩ := Finset.mem_filter.mp hd
    have hD : d≤D := by have := Finset.mem_range.mp hb;omega
    have hgc := Nat.dvd_gcd (Nat.dvd_factorial (powerful_pos hp) hD) hdiv
    have hdm := (he d hp).mp hgc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hm hdm;omega),hp,hdm⟩
  · intro hd
    obtain ⟨hb,hp,hdiv⟩ := Finset.mem_filter.mp hd
    have hD : d≤D := (Nat.le_of_dvd hm hdiv).trans hmD
    have hdn := ((he d hp).mpr hdiv).trans (Nat.gcd_dvd_right _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,hdn⟩

theorem short_offset_exact_from_exponents (D n m : ℕ) (hm : 0<m) (hmD : m≤D)
    (h : ∀ p, max 1 ((D.factorial.gcd n).factorization p)=max 1 (m.factorization p)) :
    divisorProfile D n=dZero m :=
  exact_cut_from_powerful_profile D n m hm hmD
    (fun _ hd => powerful_divisors_of_same_large_exponents
       (Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos D)) hm hd h)

theorem dZero_lt_n {n : ℕ} (hn : 1<n) : dZero n<n := by
  classical
  have hn0 : 0<n := by omega
  have hns : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hprod := Nat.prod_primeFactors_pow_factorization hn0.ne'
  unfold dZero
  conv_rhs => rw [hprod]
  apply Finset.prod_lt_prod_of_nonempty
  · intro p hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  · intro p hp
    have hP := (Nat.prime_of_mem_primeFactors hp).two_le
    exact (Nat.lt_two_pow_self (n := n.factorization p)).trans_le (Nat.pow_le_pow_left hP _)
  · exact hns

#print axioms short_offset_exact_from_exponents
#print axioms dZero_lt_n
end ErdosMultiplicity
