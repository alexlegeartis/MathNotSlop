import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace BalancedPrimeMass

def Supported (S : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∣ n → S p

def Mixed (S : ℕ → Prop) (z : ℕ) (n : ℕ) : Prop :=
  Supported (fun p => S p ∨ z < p) n

theorem large_cofactor_lt {x z n p m : ℕ}
    (hxz : x ≤ z * z) (hn : n ≤ x) (hp : z < p) (hm : n = p * m) :
    m ≤ z := by
  by_contra! hz
  have h1 : z*z ≤ p*z := Nat.mul_le_mul_right z (Nat.le_of_lt hp)
  have h2 : p*z < p*m := Nat.mul_lt_mul_of_pos_left hz (by omega)
  omega

theorem large_prime_unique {x z n p q : ℕ}
    (hxz : x ≤ z * z) (hn : n ≤ x) (hnpos : 0 < n)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hzp : z < p) (hzq : z < q)
    (hpd : p ∣ n) (hqd : q ∣ n) : p = q := by
  obtain ⟨m, hm⟩ := hpd
  have hsmall := large_cofactor_lt hxz hn hzp hm
  have hqd' : q ∣ p * m := hm ▸ hqd
  rcases hq.dvd_mul.mp hqd' with h | h
  · exact ((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one |>.symm
  · have hmpos : 0 < m := by
      by_contra! hmzero
      have h0 : m = 0 := by omega
      simp [h0] at hm
      omega
    have := Nat.le_of_dvd hmpos h
    omega

theorem split_supported {S : ℕ → Prop} {x z n : ℕ} (hxz : x ≤ z*z)
    (hn : n ≤ x) (hnpos : 0 < n) :
    Mixed S z n ↔ Supported S n ∨
      ∃! p, Nat.Prime p ∧ z < p ∧ p ∣ n ∧ Supported S (n/p) := by
  classical
  constructor
  · intro h
    by_cases hs : Supported S n
    · exact Or.inl hs
    · right
      unfold Supported at hs
      push Not at hs
      obtain ⟨p, hp, hpd, hpns⟩ := hs
      have hzp := (h p hp hpd).resolve_left hpns
      obtain ⟨m, hm⟩ := hpd
      have hmz := large_cofactor_lt hxz hn hzp hm
      have heq : n/p = m := by rw [hm,Nat.mul_comm,Nat.mul_div_cancel _ hp.pos]
      refine ⟨p, ⟨hp,hzp,⟨m,hm⟩,?_⟩, ?_⟩
      · rw [heq]
        intro q hq hqd
        have hmpos : 0 < m := by
          by_contra! h'
          have h0 : m = 0 := by omega
          simp [h0] at hm
          omega
        have hqz := (Nat.le_of_dvd hmpos hqd).trans hmz
        have hqn : q ∣ n := by rw [hm]; exact dvd_mul_of_dvd_right hqd p
        exact (h q hq hqn).resolve_right (by omega)
      · intro q hq
        exact large_prime_unique hxz hn hnpos hq.1 hp hq.2.1 hzp hq.2.2.1 ⟨m,hm⟩
  · rintro (hs | ⟨p,⟨hp,hzp,hpd,hs⟩,_⟩)
    · intro q hq hqd
      exact Or.inl (hs q hq hqd)
    · intro q hq hqd
      have heq : p * (n/p) = n := Nat.mul_div_cancel' hpd
      rw [← heq] at hqd
      rcases hq.dvd_mul.mp hqd with h | h
      · have he : q = p := (Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one
        exact Or.inr (he ▸ hzp)
      · exact Or.inl (hs q hq h)

theorem no_large_in_small {S : ℕ → Prop} {z n : ℕ}
    (hsmall : ∀ p, S p → p ≤ z) (hs : Supported S n) :
    ¬ ∃ p, Nat.Prime p ∧ z < p ∧ p ∣ n := by
  rintro ⟨p,hp,hz,hpd⟩
  exact (not_lt_of_ge (hsmall p (hs p hp hpd))) hz

#print axioms split_supported
#print axioms no_large_in_small

open scoped Classical in
theorem count_mixed {S : ℕ → Prop} [DecidablePred S] {x z : ℕ}
    (hxz : x ≤ z*z) (hsmall : ∀ p, S p → p ≤ z) :
    ((Finset.Icc 1 x).filter (Mixed S z)).card =
      ((Finset.Icc 1 x).filter (Supported S)).card +
      ∑ p ∈ (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p),
        ((Finset.Icc 1 (x/p)).filter (Supported S)).card := by
  classical
  let U := Finset.Icc 1 x
  let P := U.filter (fun p => Nat.Prime p ∧ z < p)
  let M := fun (p : ℕ) => (Finset.Icc 1 (x/p)).filter (Supported S)
  let L := U.filter (fun n => ∃ p, Nat.Prime p ∧ z < p ∧ p ∣ n ∧ Supported S (n/p))
  have hs : U.filter (Mixed S z) = (U.filter (Supported S)) ∪ L := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, L]
    constructor
    · rintro ⟨hn,h⟩
      have hn' := Finset.mem_Icc.mp hn
      rcases (split_supported hxz hn'.2 (by omega)).mp h with h' | ⟨p,h',_⟩
      · exact Or.inl ⟨hn,h'⟩
      · exact Or.inr ⟨hn,p,h'⟩
    · have next : ∀ n ∈ L, Mixed S z n := by
        intro k hk
        obtain ⟨hu,p,hp,hzp,hpd,hm⟩ := Finset.mem_filter.mp hk
        intro q hq hqd
        rw [← Nat.mul_div_cancel' hpd] at hqd
        rcases hq.dvd_mul.mp hqd with h | h
        · have he : q = p := (Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one
          exact Or.inr (he ▸ hzp)
        · exact Or.inl (hm q hq h)
      rintro (⟨hn,h⟩ | ⟨hn,p,h⟩)
      · exact ⟨hn,fun q hq hqd => Or.inl (h q hq hqd)⟩
      · exact ⟨hn,next n (Finset.mem_filter.mpr ⟨hn,p,h⟩)⟩
  have hd : Disjoint (U.filter (Supported S)) L := by
    apply Finset.disjoint_left.mpr
    intro n hn hL
    obtain ⟨_,p,hp,hzp,hpd,_⟩ := Finset.mem_filter.mp hL
    exact no_large_in_small hsmall (Finset.mem_filter.mp hn).2 ⟨p,hp,hzp,hpd⟩
  rw [hs,Finset.card_union_of_disjoint hd]
  congr 1
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun a _ => a.1 * a.2)
  · intro a ha
    obtain ⟨hP,hM⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_,hp,hzp⟩ := Finset.mem_filter.mp hP
    obtain ⟨hm,hs'⟩ := Finset.mem_filter.mp hM
    obtain ⟨hmpos,hmx⟩ := Finset.mem_Icc.mp hm
    have hprod : a.1*a.2 ≤ x := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hmx
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega)),hprod⟩,a.1,hp,hzp,⟨a.2,rfl⟩,?_⟩
    rwa [Nat.mul_comm,Nat.mul_div_cancel _ hp.pos]
  · intro a ha b hb hab
    obtain ⟨haP,haM⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hbP,hbM⟩ := Finset.mem_sigma.mp hb
    obtain ⟨_,hpa,hza⟩ := Finset.mem_filter.mp haP
    obtain ⟨_,hpb,hzb⟩ := Finset.mem_filter.mp hbP
    obtain ⟨haPos,haLim⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp haM).1
    have hn : a.1*a.2 ≤ x := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hpa.pos).mp haLim
    have hab1 := large_prime_unique hxz hn (Nat.mul_pos hpa.pos haPos) hpa hpb hza hzb ⟨_,rfl⟩ (hab.symm ▸ (show b.1 ∣ b.1*b.2 from ⟨_,rfl⟩))
    cases a with | mk ap am =>
      cases b with | mk bp bm =>
        dsimp at hab1 hab hpa
        subst bp
        have hEq := Nat.eq_of_mul_eq_mul_left hpa.pos hab
        subst bm
        rfl
  · intro n hn
    obtain ⟨hU,p,hp,hzp,hpd,hsp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos,hnx⟩ := Finset.mem_Icc.mp hU
    have he := Nat.mul_div_cancel' hpd
    have hdvd : p ≤ n := Nat.le_of_dvd hnpos hpd
    have hqpos : 1 ≤ n/p := by
      by_contra! h
      have h0 : n/p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      rw [h0,Nat.mul_zero] at he
      omega
    refine ⟨⟨p,n/p⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hdvd.trans hnx⟩,hp,hzp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos,Nat.div_le_div_right hnx⟩,hsp⟩
#print axioms count_mixed
end BalancedPrimeMass
