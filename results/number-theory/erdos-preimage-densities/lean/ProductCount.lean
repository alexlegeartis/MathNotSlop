import ExponentProduct

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

abbrev exponentChoices (n : ℕ) := (p : n.primeFactors) → Fin (n.factorization p.1)

noncomputable def choiceEncode {n d : ℕ} (hn : 0<n) (hp : Powerful d) (hd : d∣n) :
    exponentChoices n := fun p => ⟨d.factorization p.1-1, by
      have h := (Nat.factorization_le_iff_dvd (powerful_pos hp).ne' hn.ne').2 hd p.1
      have hpn : 0 < n.factorization p.1 := by
        have hmem : p.1 ∈ n.factorization.support := p.2
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      omega⟩

noncomputable def decodeFinsupp {n : ℕ} (c : exponentChoices n) : ℕ →₀ ℕ :=
  Finsupp.onFinset n.primeFactors
    (fun p => if h : p∈n.primeFactors then
      if (c ⟨p,h⟩).1 = 0 then 0 else (c ⟨p,h⟩).1+1 else 0)
    (by intro p hp; by_contra h; simp [h] at hp)

noncomputable def decodeExponentPos {n : ℕ} (c : exponentChoices n) : ℕ+ :=
  Nat.factorizationEquiv.symm ⟨decodeFinsupp c,fun p hp => by
    have H : p ∈ n.primeFactors := by
      by_contra h
      exact (Finsupp.mem_support_iff.mp hp) (by simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_neg h])
    exact Nat.prime_of_mem_primeFactors H⟩

noncomputable def decodeExponent {n : ℕ} (c : exponentChoices n) : ℕ :=
  (decodeExponentPos c).1

theorem decode_positive {n : ℕ} (c : exponentChoices n) : 0<decodeExponent c :=
  (decodeExponentPos c).2

theorem decode_factorization {n : ℕ} (c : exponentChoices n) :
    (decodeExponent c).factorization = decodeFinsupp c := by
  change (Nat.factorizationEquiv (decodeExponentPos c)).1 = decodeFinsupp c
  unfold decodeExponentPos
  rw [Nat.factorizationEquiv.apply_symm_apply]

theorem decode_powerful {n : ℕ} (c : exponentChoices n) : Powerful (decodeExponent c) := by
  apply (powerful_iff_no_one (decode_positive c)).2
  rw [decode_factorization]
  intro p
  by_cases h : p∈n.primeFactors
  · simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_pos h]
    split <;> omega
  · simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_neg h]; omega

theorem decode_dvd {n : ℕ} (hn : 0<n) (c : exponentChoices n) : (decodeExponent c)∣n := by
  apply (Nat.factorization_le_iff_dvd (decode_positive c).ne' hn.ne').1
  rw [decode_factorization]
  intro p
  by_cases h : p∈n.primeFactors
  · simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_pos h]
    have hi : (c ⟨p,h⟩).1 < n.factorization p := (c ⟨p,h⟩).isLt
    split <;> omega
  · simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_neg h]; omega

theorem encode_decode {n : ℕ} (hn : 0<n) (c : exponentChoices n) :
    choiceEncode hn (decode_powerful c) (decode_dvd hn c) = c := by
  funext p
  apply Fin.ext
  change ((decodeExponent c).factorization p.1)-1=(c p).1
  rw [decode_factorization]
  simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_pos p.2]
  change (if (c p).1=0 then 0 else (c p).1+1)-1=(c p).1
  split <;> omega

theorem decode_encode {n d : ℕ} (hn : 0<n) (hp : Powerful d) (hd : d∣n) :
    (decodeExponent (choiceEncode hn hp hd)) = d := by
  apply Nat.factorization_inj (decode_positive (choiceEncode hn hp hd)).ne' (powerful_pos hp).ne'
  rw [decode_factorization]
  ext p
  by_cases h : p∈n.primeFactors
  · simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_pos h]
    change (if d.factorization p-1=0 then 0 else (d.factorization p-1)+1) = d.factorization p
    have H := (powerful_iff_no_one (powerful_pos hp)).1 hp p
    split <;> omega
  · have H : n.factorization p=0 := Finsupp.notMem_support_iff.mp h
    have hle := (Nat.factorization_le_iff_dvd (powerful_pos hp).ne' hn.ne').2 hd p
    simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_neg h,show d.factorization p=0 by omega]

noncomputable def divisorChoicesEquiv (n : ℕ) (hn : 0<n) :
    {d // d ∈ (Finset.range (n+1)).filter (fun j => Powerful j∧j∣n)} ≃ exponentChoices n where
  toFun := fun d => choiceEncode hn (Finset.mem_filter.mp d.2).2.1 (Finset.mem_filter.mp d.2).2.2
  invFun := fun c => ⟨decodeExponent c, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hn (decode_dvd hn c);omega),
      decode_powerful c,decode_dvd hn c⟩⟩
  left_inv := fun d => Subtype.ext (decode_encode hn _ _)
  right_inv := encode_decode hn

theorem divisorProfile_product (n : ℕ) (hn : 0<n) :
    divisorProfile n n = ∏ p ∈ n.primeFactors, n.factorization p := by
  classical
  have H := Fintype.card_congr (divisorChoicesEquiv n hn)
  rw [Fintype.card_pi] at H
  simp only [Fintype.card_coe,Fintype.card_fin] at H
  rw [←Finset.attach_eq_univ,Finset.prod_attach] at H
  exact H

#print axioms divisorProfile_product
end ErdosMultiplicity
