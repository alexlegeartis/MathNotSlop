import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic

/- OneLarge -/
section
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
end BalancedPrimeMass
end

/- Sieve -/
section
open scoped BigOperators
namespace BalancedPrimeMass

theorem card_multiples (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun n => d ∣ n)).card = x / d := by
  have hc : (Finset.Icc 1 (x/d)).card = x/d := by simp
  rw [← hc]
  symm
  apply Finset.card_bij (fun m _ => d*m)
  · intro m hm
    obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hm
    have h := (Nat.le_div_iff_mul_le hd).mp hm2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hm1, by simpa [Nat.mul_comm] using h⟩,m,rfl⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro n hn
    obtain ⟨hn',hnd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn'
    have he := Nat.mul_div_cancel' hnd
    have hp : 0 < n/d := by
      by_contra! h'
      have h0 := Nat.eq_zero_of_le_zero h'
      rw [h0,Nat.mul_zero] at he
      omega
    exact ⟨n/d,Finset.mem_Icc.mpr ⟨hp,Nat.div_le_div_right hn2⟩,he⟩

theorem all_prime_dvd_iff (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (n : ℕ) :
    (∀ p∈s, p ∣ n) ↔ (∏ p∈s,p) ∣ n := by
  constructor
  · intro h
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hpa := hs a (Finset.mem_insert_self a s)
      have hps p (hp : p∈s) := hs p (Finset.mem_insert_of_mem hp)
      exact (hpa.coprime_iff_not_dvd.mpr (by
        intro hd
        obtain ⟨b,hb,hdb⟩ := ((Nat.prime_iff.mp hpa).dvd_finsetProd_iff (fun p : ℕ => p)).mp hd
        have he := (Nat.dvd_prime (hps b hb)).mp hdb |>.resolve_left hpa.ne_one
        exact ha (he ▸ hb))).mul_dvd_of_dvd_of_dvd
          (h a (Finset.mem_insert_self a s))
          (ih hps (fun p hp => h p (Finset.mem_insert_of_mem hp)))
  · intro h a ha
    exact (Finset.dvd_prod_of_mem _ ha).trans h

theorem pointwise_sieve (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (n : ℕ) :
    (if ∀ p∈s, ¬p ∣ n then (1 : ℤ) else 0) =
      ∑ t∈s.powerset, (-1 : ℤ)^t.card * (if (∏ p∈t,p) ∣ n then 1 else 0) := by
  have h1 : (if ∀ p∈s, ¬p ∣ n then (1 : ℤ) else 0) =
      ∏ p ∈ s, (1 + if p ∣ n then (-1 : ℤ) else 0) := by
    split_ifs with hh
    · exact (Finset.prod_eq_one (fun p hp => by simp [hh p hp])).symm
    · push Not at hh
      obtain ⟨p,hp,hd⟩ := hh
      symm
      apply Finset.prod_eq_zero hp
      simp [hd]
  rw [h1,Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t ht
  have hts := Finset.mem_powerset.mp ht
  have htprime : ∀ p∈t, Nat.Prime p := fun p hp => hs p (hts hp)
  by_cases hd : ∀ p∈t, p ∣ n
  · rw [if_pos ((all_prime_dvd_iff t htprime n).mp hd),mul_one]
    calc
      _ = ∏ _p ∈ t, (-1 : ℤ) := Finset.prod_congr rfl (fun p hp => by simp [hd p hp])
      _ = _ := Finset.prod_const _
  · rw [if_neg (fun h => hd ((all_prime_dvd_iff t htprime n).mpr h)),mul_zero]
    push Not at hd
    obtain ⟨p,hp,hnd⟩ := hd
    exact Finset.prod_eq_zero hp (by simp [hnd])

theorem exact_sieve (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (x : ℕ) :
    (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℤ) =
      ∑ t∈s.powerset, (-1 : ℤ)^t.card * (x / (∏ p∈t,p) : ℕ) := by
  classical
  rw [← Finset.sum_boole]
  simp_rw [pointwise_sieve s hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.mul_sum,Finset.sum_boole]
  rw [card_multiples]
  exact Finset.prod_pos (fun p hp => (hs p ((Finset.mem_powerset.mp ht) hp)).pos)

end BalancedPrimeMass
end

/- Bonferroni -/
section
open scoped BigOperators
namespace BalancedPrimeMass

theorem point_count_level (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (n j : ℕ) :
    (∑ t ∈ s.powersetCard j, (if (∏ p∈t,p) ∣ n then (1 : ℤ) else 0)) =
      ((s.filter (fun p => p ∣ n)).card.choose j : ℤ) := by
  rw [Finset.sum_boole]
  norm_cast
  rw [← Finset.card_powersetCard j (s.filter (fun p => p ∣ n))]
  congr 1
  ext t
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨ht,hcard⟩,hd⟩
    exact ⟨fun p hp => Finset.mem_filter.mpr ⟨ht hp,
      (all_prime_dvd_iff t (fun q hq => hs q (ht hq)) n).mpr hd p hp⟩,hcard⟩
  · rintro ⟨ht,hcard⟩
    have hts : t ⊆ s := fun p hp => (Finset.mem_filter.mp (ht hp)).1
    exact ⟨⟨hts,hcard⟩,(all_prime_dvd_iff t (fun q hq => hs q (hts hq)) n).mp
      (fun p hp => (Finset.mem_filter.mp (ht hp)).2)⟩

theorem point_bonferroni (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (n k : ℕ) :
    |(∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j *
      (∑ t ∈ s.powersetCard j, (if (∏ p∈t,p) ∣ n then (1 : ℤ) else 0))) -
      (if ∀ p∈s, ¬ p ∣ n then (1 : ℤ) else 0)| ≤
      ∑ t ∈ s.powersetCard (k+1), (if (∏ p∈t,p) ∣ n then (1 : ℤ) else 0) := by
  simp_rw [point_count_level s hs]
  have hz : (∀ p∈s, ¬ p ∣ n) ↔ (s.filter (fun p => p ∣ n)).card = 0 := by
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  by_cases h : (s.filter (fun p => p ∣ n)).card = 0
  · rw [if_pos (hz.mpr h)]
    simp only [h]
    have hstep : ∀ j : ℕ, (-1 : ℤ)^j * (Nat.choose 0 j : ℤ) = if j = 0 then 1 else 0 := by
      intro j
      cases j with
      | zero => simp
      | succ j => simp
    simp_rw [hstep]
    simp
  · rw [if_neg (fun h' => h (hz.mp h')),sub_zero]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hm,Int.alternating_sum_range_choose_eq_choose,abs_mul]
    simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    rw [Nat.choose_succ_succ]; omega

open scoped Classical in
theorem truncated_sieve_error (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (x k : ℕ) :
    |(∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j *
       ∑ t∈s.powersetCard j, (x / (∏ p∈t,p) : ℕ)) -
       (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℤ)| ≤
       ∑ t∈s.powersetCard (k+1), (x / (∏ p∈t,p) : ℕ) := by
  classical
  let f (n j : ℕ) := ∑ t∈s.powersetCard j, (if (∏ p∈t,p) ∣ n then (1 : ℤ) else 0)
  have level (j : ℕ) :
      (∑ n∈Finset.Icc 1 x, f n j) = ∑ t∈s.powersetCard j, (x / (∏ p∈t,p) : ℕ) := by
    dsimp [f]
    rw [Finset.sum_comm, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.sum_boole, card_multiples]
    exact Finset.prod_pos (fun p hp => (hs p ((Finset.mem_powersetCard.mp ht).1 hp)).pos)
  rw [← level (k+1), ← Finset.sum_boole]
  simp_rw [← level,Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n _
  exact point_bonferroni s hs n k

end BalancedPrimeMass
end

/- ErrorBound -/
section
open scoped BigOperators
namespace BalancedPrimeMass

private theorem rat_div_round (x d : ℕ) : |(x/d : ℚ) - (x/d : ℕ)| ≤ 1 := by
  have h : ⌊(x / d : ℚ)⌋ = ((x/d : ℕ) : ℤ) := by
    simpa only [Int.natCast_ediv] using Rat.floor_natCast_div_natCast x d
  have hlo := Int.floor_le (x / d : ℚ)
  have hhi := Int.lt_floor_add_one (x / d : ℚ)
  rw [h] at hlo hhi
  simp only [Int.cast_natCast] at hlo hhi
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

open scoped Classical in
theorem truncated_sieve_with_floors (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (x k : ℕ) :
    |(∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j *
       ∑ t∈s.powersetCard j, (x : ℚ)/(∏ p∈t,p : ℕ)) -
       (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℚ)| ≤
       (∑ j∈Finset.range (k+1), (s.card.choose j : ℚ)) +
       ∑ t∈s.powersetCard (k+1), (x : ℚ)/(∏ p∈t,p : ℕ) := by
  classical
  let a : ℚ := ∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j *
       ∑ t∈s.powersetCard j, (x : ℚ)/(∏ p∈t,p : ℕ)
  let b : ℚ := ∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j *
       ∑ t∈s.powersetCard j, ((x / (∏ p∈t,p) : ℕ) : ℚ)
  let c : ℚ := (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℚ)
  change |a-c| ≤ _
  have hround : |a-b| ≤ ∑ j∈Finset.range (k+1), (s.card.choose j : ℚ) := by
    dsimp [a,b]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hones : (∑ _t ∈ s.powersetCard j, (1 : ℚ)) = (s.card.choose j : ℚ) := by
      simp [Finset.card_powersetCard]
    rw [← hones]
    exact Finset.sum_le_sum (fun t _ => rat_div_round x (∏ p∈t,p))
  have hcount : |b-c| ≤ ∑ t∈s.powersetCard (k+1), ((x/(∏ p∈t,p) : ℕ) : ℚ) := by
    dsimp [b,c]
    have hi := (@Int.cast_le ℚ _ _ _ _).mpr (truncated_sieve_error s hs x k)
    simp only [Int.cast_abs, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_sum] at hi
    exact hi
  have htail : |b-c| ≤ ∑ t∈s.powersetCard (k+1), (x : ℚ)/(∏ p∈t,p : ℕ) :=
    hcount.trans (Finset.sum_le_sum (fun _ _ => Nat.cast_div_le))
  calc
    |a-c| = |(a-b)+(b-c)| := by congr 1; linarith
    _ ≤ |a-b|+|b-c| := abs_add_le _ _
    _ ≤ _ := add_le_add hround htail

end BalancedPrimeMass
end

/- SymmetricBound -/
section
open scoped BigOperators
namespace BalancedPrimeMass

private theorem binomial_two_terms {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    b^(k+1) + (k+1 : ℕ)*a*b^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
    rw [← pow_succ] at h
    have hp : 0 ≤ (k+1 : ℕ)*a*a*b^k := by positivity
    push_cast at h hp ⊢
    rw [show k+1+1=k+1+1 by rfl, pow_succ b (k+1), pow_succ b k]
    rw [pow_succ b k] at h
    nlinarith only [h,hp]

theorem factorial_esym_le_pow (s : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ p∈s, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℚ) * (∑ t∈s.powersetCard k, ∏ p∈t,w p) ≤ (∑ p∈s,w p)^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < k+1)]
  | @insert a s ha ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ha0 := hw a (Finset.mem_insert_self a s)
      have hs0 p (hp : p ∈ s) := hw p (Finset.mem_insert_of_mem hp)
      have hsum0 : 0 ≤ ∑ p∈s,w p := Finset.sum_nonneg hs0
      rw [Finset.powersetCard_succ_insert ha k, Finset.sum_union]
      · rw [Finset.sum_insert ha]
        have hnot (t : Finset ℕ) (ht : t∈s.powersetCard k) : a∉t :=
          fun hh => ha ((Finset.mem_powersetCard.mp ht).1 hh)
        rw [Finset.sum_image (fun t ht u hu h => by
          have e := congrArg (fun s : Finset ℕ => s.erase a) h
          simpa [Finset.erase_insert, hnot t ht, hnot u hu] using e)]
        have hprod : (∑ t∈s.powersetCard k, ∏ p∈insert a t,w p) =
              w a * (∑ t∈s.powersetCard k, ∏ p∈t,w p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun t ht => Finset.prod_insert (hnot t ht))
        rw [hprod]
        have h1 := ih hs0 (k+1)
        have h2 := mul_le_mul_of_nonneg_left (ih hs0 k)
          (show 0 ≤ (k+1 : ℕ) * w a by positivity)
        have h3 := binomial_two_terms ha0 hsum0 k
        rw [Nat.factorial_succ,Nat.cast_mul] at h1 ⊢
        push_cast at h1 h2 h3 ⊢
        nlinarith only [h1,h2,h3]
      · apply Finset.disjoint_left.mpr
        intro t ht hmap
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hmap
        exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self a u))

end BalancedPrimeMass
end

/- EulerTail -/
section
open scoped BigOperators
namespace BalancedPrimeMass

def es (s : Finset ℕ) (w : ℕ → ℚ) (j : ℕ) := ∑ t∈s.powersetCard j, ∏ p∈t,w p

def truncEuler (s : Finset ℕ) (w : ℕ → ℚ) (k : ℕ) :=
    ∑ j∈Finset.range (k+1), (-1 : ℚ)^j * es s w j

def euler (s : Finset ℕ) (w : ℕ → ℚ) := ∏ p∈s, (1-w p)

theorem es_zero (s : Finset ℕ) (w : ℕ → ℚ) : es s w 0 = 1 := by simp [es]

theorem es_insert {s : Finset ℕ} {a : ℕ} (ha : a∉s) (w : ℕ → ℚ) (j : ℕ) :
    es (insert a s) w (j+1) = es s w (j+1) + w a*es s w j := by
  have hnot (t : Finset ℕ) (ht : t∈s.powersetCard j) : a∉t :=
    fun hh => ha ((Finset.mem_powersetCard.mp ht).1 hh)
  unfold es
  rw [Finset.powersetCard_succ_insert ha j,Finset.sum_union]
  · rw [Finset.sum_image (fun t ht u hu h => by
      have e := congrArg (fun s : Finset ℕ => s.erase a) h
      simpa [Finset.erase_insert,hnot t ht,hnot u hu] using e)]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun t ht => Finset.prod_insert (hnot t ht))
  · apply Finset.disjoint_left.mpr
    intro t ht hmap
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hmap
    exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self a u))

theorem trunc_insert {s : Finset ℕ} {a : ℕ} (ha : a∉s) (w : ℕ → ℚ) (k : ℕ) :
    truncEuler (insert a s) w (k+1) = truncEuler s w (k+1) - w a*truncEuler s w k := by
  unfold truncEuler
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (n:=k+1)]
  simp only [es_zero,pow_zero,one_mul]
  simp_rw [es_insert ha w,pow_succ,mul_add]
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  have h2 : (∑ x ∈ Finset.range (k+1), (-1 : ℚ)^x * -1 * (w a * es s w x)) =
            ∑ x ∈ Finset.range (k+1), -(w a * ((-1 : ℚ)^x * es s w x)) := by
    apply Finset.sum_congr rfl; intro _ _; ring
  rw [h2,Finset.sum_neg_distrib]
  ring

def signedTail (s : Finset ℕ) (w : ℕ → ℚ) (k : ℕ) :=
  (-1 : ℚ)^(k+1)*(euler s w - truncEuler s w k)

theorem signedTail_insert {s : Finset ℕ} {a : ℕ} (ha : a∉s) (w : ℕ → ℚ) (k : ℕ) :
    signedTail (insert a s) w k = (1-w a)*signedTail s w k + w a*es s w k := by
  unfold signedTail euler
  rw [Finset.prod_insert ha]
  cases k with
  | zero => simp [truncEuler,es_zero]; ring
  | succ k =>
    rw [trunc_insert ha,show truncEuler s w (k+1)=truncEuler s w k+(-1 : ℚ)^(k+1)*es s w (k+1) by
      unfold truncEuler; rw [Finset.sum_range_succ]]
    rw [pow_succ (-1 : ℚ) (k+1)]
    have hh : ((-1 : ℚ)^(k+1))^2=1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    calc
      _ = (1-w a)*(((-1 : ℚ)^(k+1)*(-1)) *
          ((∏ p∈s, (1-w p))-(truncEuler s w k+(-1 : ℚ)^(k+1)*es s w (k+1)))) +
          w a*((-1 : ℚ)^(k+1))^2*es s w (k+1) := by ring
      _ = _ := by rw [hh,mul_one]

theorem signedTail_bound (s : Finset ℕ) (w : ℕ → ℚ) (k : ℕ)
    (hw : ∀ p∈s, 0≤w p ∧ w p≤1) :
    0 ≤ signedTail s w k ∧ signedTail s w k ≤ es s w (k+1) := by
  induction s using Finset.induction_on with
  | empty =>
    have es0 (j : ℕ) : es ∅ w j = if j=0 then 1 else 0 := by
      split_ifs with hj
      · simp [hj,es_zero]
      · have h : (∅ : Finset ℕ).card < j := by simp; omega
        simp [es,Finset.powersetCard_eq_empty.mpr h]
    have ht : truncEuler ∅ w k = 1 := by
      unfold truncEuler
      simp_rw [es0,mul_ite,mul_zero]
      simp
    simp [signedTail,euler,ht,es0]
  | @insert a s ha ih =>
    have hwa := hw a (Finset.mem_insert_self a s)
    have hws p (hp : p∈s) := hw p (Finset.mem_insert_of_mem hp)
    have h := ih hws
    have es0 : 0≤es s w k := Finset.sum_nonneg (fun t ht =>
      Finset.prod_nonneg (fun p hp => (hws p ((Finset.mem_powersetCard.mp ht).1 hp)).1))
    rw [signedTail_insert ha,es_insert ha]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hwa.2) h.1) (mul_nonneg hwa.1 es0)
    · have hh : 0≤w a * signedTail s w k := mul_nonneg hwa.1 h.1
      nlinarith only [h.2,hh]


open scoped Classical in
theorem uniform_avoidance_error (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (x k : ℕ) :
    |(((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℚ) -
      x * euler s (fun p => 1/(p : ℚ))| ≤
      (∑ j∈Finset.range (k+1), (s.card.choose j : ℚ)) +
      2*x*((∑ p∈s, (1 : ℚ)/p)^(k+1) / ((k+1).factorial : ℚ)) := by
  classical
  let w (p : ℕ) : ℚ := 1/(p : ℚ)
  let A : ℚ := (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬p ∣ n)).card : ℚ)
  have hw (p : ℕ) (hp : p∈s) : 0 ≤ w p ∧ w p ≤ 1 := by
    have h : (1 : ℚ) ≤ p := by exact_mod_cast (hs p hp).pos
    have hpos : (0 : ℚ) < p := lt_of_lt_of_le (by norm_num) h
    exact ⟨by positivity, (div_le_iff₀ hpos).mpr (by simpa using h)⟩
  have he (t : Finset ℕ) : (∏ p∈t,w p) = 1/(∏ p∈t,p : ℕ) := by
    simp [w,Nat.cast_prod,one_div,Finset.prod_inv_distrib]
  have h1 : |(x : ℚ)*truncEuler s w k - A| ≤
      (∑ j∈Finset.range (k+1), (s.card.choose j : ℚ)) + x*es s w (k+1) := by
    have ht := truncated_sieve_with_floors s hs x k
    simp_rw [Finset.mul_sum] at ht
    dsimp [A,truncEuler,es]
    simp_rw [he,Finset.mul_sum]
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,one_mul] using ht
  have htb := signedTail_bound s w k hw
  have h2 : |euler s w-truncEuler s w k| ≤ es s w (k+1) := by
    have heq : |signedTail s w k| = |euler s w-truncEuler s w k| := by
      simp [signedTail,abs_mul,abs_pow]
    rw [← heq,abs_of_nonneg htb.1]
    exact htb.2
  have h3 : es s w (k+1) ≤ (∑ p∈s,w p)^(k+1)/((k+1).factorial : ℚ) := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (k+1))).mpr
    rw [mul_comm]
    exact factorial_esym_le_pow s w (fun p hp => (hw p hp).1) (k+1)
  have hx : 0≤ (x : ℚ) := Nat.cast_nonneg _
  have h4 : |(x : ℚ)*truncEuler s w k - x*euler s w| ≤ x*es s w (k+1) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hx,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h2 hx
  change |A-x*euler s w| ≤ _
  rw [abs_sub_comm A]
  calc
    _ = |(x*euler s w-x*truncEuler s w k)+(x*truncEuler s w k-A)| := by congr 1; ring
    _ ≤ |x*euler s w-x*truncEuler s w k|+|x*truncEuler s w k-A| := abs_add_le _ _
    _ ≤ x*es s w (k+1)+((∑ j∈Finset.range (k+1), (s.card.choose j : ℚ)) + x*es s w (k+1)) := by
      rw [abs_sub_comm (x*euler s w)]
      exact add_le_add h4 h1
    _ ≤ _ := by
      have h5 := mul_le_mul_of_nonneg_left h3 hx
      dsimp [w] at h5
      linarith

end BalancedPrimeMass
end

/- Removal -/
section
open scoped BigOperators
namespace BalancedPrimeMass

def Avoid (s : Finset ℕ) (n : ℕ) : Prop := ∀ p∈s, ¬p ∣ n

theorem avoid_mul_large {s : Finset ℕ} {z p m : ℕ}
    (hs : ∀ q∈s, Nat.Prime q ∧ q ≤ z) (hp : Nat.Prime p) (hzp : z<p) :
    Avoid s (p*m) ↔ Avoid s m := by
  constructor
  · intro h q hq hm
    exact h q hq (dvd_mul_of_dvd_right hm p)
  · intro h q hq hdiv
    rcases (hs q hq).1.dvd_mul.mp hdiv with hd | hd
    · have he := (Nat.dvd_prime hp).mp hd |>.resolve_left (hs q hq).1.ne_one
      have := (hs q hq).2
      omega
    · exact h q hq hd

open scoped Classical in
theorem count_avoidance_large (s : Finset ℕ) {x z : ℕ}
    (hxs : x ≤ z*z) (hs : ∀ q∈s, Nat.Prime q ∧ q ≤ z) :
    ((Finset.Icc 1 x).filter (fun n => Avoid s n ∧ ∃ p, Nat.Prime p ∧ z < p ∧ p ∣ n)).card =
      ∑ p∈(Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p),
        ((Finset.Icc 1 (x/p)).filter (Avoid s)).card := by
  classical
  let P := (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p)
  let M := fun p : ℕ => (Finset.Icc 1 (x/p)).filter (Avoid s)
  change _ = ∑ p∈P,(M p).card
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun a _ => a.1*a.2)
  · intro a ha
    obtain ⟨hP,hM⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_,hp,hzp⟩ := Finset.mem_filter.mp hP
    obtain ⟨hm,havoid⟩ := Finset.mem_filter.mp hM
    obtain ⟨hmpos,hmx⟩ := Finset.mem_Icc.mp hm
    have hprod : a.1*a.2 ≤ x := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hmx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hmpos,hprod⟩,
      (avoid_mul_large hs hp hzp).mpr havoid,a.1,hp,hzp,⟨a.2,rfl⟩⟩
  · intro a ha b hb hab
    obtain ⟨haP,haM⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hbP,hbM⟩ := Finset.mem_sigma.mp hb
    obtain ⟨_,hpa,hza⟩ := Finset.mem_filter.mp haP
    obtain ⟨_,hpb,hzb⟩ := Finset.mem_filter.mp hbP
    obtain ⟨haPos,haLim⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp haM).1
    have hn : a.1*a.2 ≤ x := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hpa.pos).mp haLim
    have hab1 := large_prime_unique hxs hn (Nat.mul_pos hpa.pos haPos) hpa hpb hza hzb ⟨_,rfl⟩
      (hab.symm ▸ (show b.1 ∣ b.1*b.2 from ⟨_,rfl⟩))
    cases a with | mk ap am =>
      cases b with | mk bp bm =>
        dsimp at hab1 hab hpa
        subst bp
        have hEq := Nat.eq_of_mul_eq_mul_left hpa.pos hab
        subst bm
        rfl
  · intro n hn
    obtain ⟨hnI,hnA,p,hp,hzp,hpd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos,hnx⟩ := Finset.mem_Icc.mp hnI
    have he := Nat.mul_div_cancel' hpd
    have hqpos : 1 ≤ n/p := by
      by_contra! h
      have h0 : n/p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      rw [h0,Nat.mul_zero] at he
      omega
    have hm : Avoid s (n/p) := by
      apply (avoid_mul_large hs hp hzp).mp
      rw [he]
      exact hnA
    refine ⟨⟨p,n/p⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hnpos hpd).trans hnx⟩,hp,hzp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos,Nat.div_le_div_right hnx⟩,hm⟩

open scoped Classical in
theorem count_complement (s : Finset ℕ) {x z : ℕ}
    (hxs : x ≤ z*z) (hs : ∀ q∈s, Nat.Prime q ∧ q ≤ z) :
    ((Finset.Icc 1 x).filter (Supported (fun p => p ≤ z ∧ p ∉ s))).card +
      (∑ p∈(Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p),
        ((Finset.Icc 1 (x/p)).filter (Avoid s)).card) =
    ((Finset.Icc 1 x).filter (Avoid s)).card := by
  classical
  rw [← count_avoidance_large s hxs hs]
  let a := (Finset.Icc 1 x).filter (Supported (fun p => p ≤ z ∧ p ∉ s))
  let b := (Finset.Icc 1 x).filter (fun n => Avoid s n ∧ ∃ p, Nat.Prime p ∧ z < p ∧ p ∣ n)
  change a.card + b.card = _
  have h : Disjoint a b := Finset.disjoint_left.mpr (by
    intro n hna hnb
    obtain ⟨_,_,p,hp,hzp,hpd⟩ := Finset.mem_filter.mp hnb
    have h := (Finset.mem_filter.mp hna).2 p hp hpd
    exact (not_lt_of_ge h.1) hzp)
  rw [← Finset.card_union_of_disjoint h]
  congr 1
  ext n
  simp only [a,b,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (⟨hn,hna⟩ | ⟨hn,hnb,_⟩)
    · exact ⟨hn,fun p hp hd => (hna p (hs p hp).1 hd).2 hp⟩
    · exact ⟨hn,hnb⟩
  · rintro ⟨hn,hna⟩
    by_cases hQ : ∃ p, Nat.Prime p ∧ z < p ∧ p ∣ n
    · exact Or.inr ⟨hn,hna,hQ⟩
    · exact Or.inl ⟨hn,fun p hp hd =>
        ⟨Nat.le_of_not_gt (fun h => hQ ⟨p,hp,h,hd⟩),fun hm => hna p hm hd⟩⟩


theorem swap_large_prime_sum (F : ℕ→Prop) [DecidablePred F] (x z : ℕ) :
    (∑ p∈(Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p),
      ((Finset.Icc 1 (x/p)).filter F).card) =
    (∑ m∈(Finset.Icc 1 (x/(z+1))).filter F,
      ((Finset.Icc 1 (x/m)).filter (fun p => Nat.Prime p ∧ z < p)).card) := by
  let P := (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z<p)
  let M := (Finset.Icc 1 (x/(z+1))).filter F
  change (∑ p∈P, ((Finset.Icc 1 (x/p)).filter F).card) =
    ∑ m∈M, ((Finset.Icc 1 (x/m)).filter (fun p => Nat.Prime p ∧ z<p)).card
  have hM (p : ℕ) (hp : p∈P) :
      (Finset.Icc 1 (x/p)).filter F = M.filter (fun m => p*m ≤ x) := by
    have h := (Finset.mem_filter.mp hp).2
    ext m
    simp only [Finset.mem_filter, M,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm,hmx⟩,hf⟩
      have he : p*m≤x := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le h.1.pos).mp hmx
      refine ⟨⟨⟨hm, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,hf⟩,he⟩
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right m h.2).trans he
    · rintro ⟨⟨⟨hm,_⟩,hf⟩,he⟩
      rw [Nat.mul_comm] at he
      exact ⟨⟨hm,(Nat.le_div_iff_mul_le h.1.pos).mpr he⟩,hf⟩
  have hP (m : ℕ) (hm : m∈M) :
      (Finset.Icc 1 (x/m)).filter (fun p => Nat.Prime p ∧ z<p) =
        P.filter (fun p => p*m≤x) := by
    have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    ext p
    simp only [Finset.mem_filter,P,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp,hpx⟩,hf⟩
      have he := (Nat.le_div_iff_mul_le h).mp hpx
      have hh : p*1≤p*m := Nat.mul_le_mul_left p h
      simp only [Nat.mul_one] at hh
      exact ⟨⟨⟨hp,hh.trans he⟩,hf⟩,he⟩
    · rintro ⟨⟨⟨hp,_⟩,hf⟩,he⟩
      exact ⟨⟨hp,(Nat.le_div_iff_mul_le h).mpr he⟩,hf⟩
  rw [Finset.sum_congr rfl (fun p hp => congrArg Finset.card (hM p hp))]
  rw [Finset.sum_congr rfl (fun m hm => congrArg Finset.card (hP m hm))]
  have hbool (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ i∈s, (if p i then (1 : ℕ) else 0) := by simp
  simp_rw [hbool]
  exact Finset.sum_comm

end BalancedPrimeMass
end

/- Rankin -/
section
open scoped BigOperators
namespace BalancedPrimeMass

noncomputable def natRpow (r : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^r
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)

theorem finite_prime_series (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) {r : ℝ} (hr : r<0) :
    HasSum (fun m : Nat.factoredNumbers s => ((m : ℕ): ℝ)^r)
      (∏ p∈s, (1-(p : ℝ)^r)⁻¹) := by
  have hh : ∀ {p : ℕ}, p.Prime → ‖natRpow r p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)^r‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hr
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hh s).2
  rwa [Finset.filter_true_of_mem hs] at h

open scoped Classical in
theorem weighted_count_upper (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) {r : ℝ} (hr : r<0) (x : ℕ) :
    (∑ n∈(Finset.Icc 1 x).filter (Supported (fun p => p ∈ s)), (n : ℝ)^r)
      ≤ ∏ p∈s, (1-(p : ℝ)^r)⁻¹ := by
  classical
  let T := (Finset.Icc 1 x).filter (Supported (fun p => p∈s))
  let f : {n // n∈T} ↪ Nat.factoredNumbers s :=
    ⟨fun n => ⟨n.val, Nat.mem_factoredNumbers'.mpr (Finset.mem_filter.mp n.prop).2⟩,
      fun a b h => Subtype.ext (congrArg (fun u : Nat.factoredNumbers s => u.val) h)⟩
  have h := finite_prime_series s hs hr
  have hb := h.summable.sum_le_tsum (T.attach.map f) (fun n _ => by positivity)
  rw [h.tsum_eq,Finset.sum_map] at hb
  change (∑ n∈T.attach, (n.val : ℝ)^r) ≤ _ at hb
  rw [Finset.sum_attach T (fun n : ℕ => (n : ℝ)^r)] at hb
  exact hb

open scoped Classical in
theorem rankin_count (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) {r : ℝ} (hr : 0<r) {x : ℕ}
    (hx : 0<x) :
    (((Finset.Icc 1 x).filter (Supported (fun p => p∈s))).card : ℝ) ≤
      (x : ℝ)^r * ∏ p∈s, (1-(p : ℝ)^(-r))⁻¹ := by
  classical
  let T := (Finset.Icc 1 x).filter (Supported (fun p => p∈s))
  have hsum := weighted_count_upper s hs (neg_lt_zero.mpr hr) x
  have h1 : (T.card : ℝ)*(x : ℝ)^(-r) ≤ ∑ n∈T, (n : ℝ)^(-r) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hlo) (by exact_mod_cast hhi) (by linarith)
  have hh : (0 : ℝ) < (x : ℝ)^r := Real.rpow_pos_of_pos (by exact_mod_cast hx) r
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hx' (-r))).mpr (h1.trans hsum)
  rw [Real.rpow_neg hx'.le,div_inv_eq_mul,mul_comm] at h
  exact h


open scoped Classical in
theorem avoidance_harmonic_bound (s : Finset ℕ) (hs0 : ∀ p∈s,Nat.Prime p) (t : ℕ) :
    (∑ m∈(Finset.Icc 1 t).filter (Avoid s), (m : ℝ)⁻¹) ≤
      ∏ p∈((Finset.Icc 1 t).filter (fun p => Nat.Prime p ∧ p ∉ s)),
        (1-(p : ℝ)⁻¹)⁻¹ := by
  let S := (Finset.Icc 1 t).filter (fun p => Nat.Prime p ∧ p∉s)
  have hs : ∀ p∈S,Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have he : (Finset.Icc 1 t).filter (Avoid s) =
      (Finset.Icc 1 t).filter (Supported (fun p => p∈S)) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm,ha⟩
      obtain ⟨hm1,hmt⟩ := Finset.mem_Icc.mp hm
      refine ⟨hm,fun p hp hd => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hm1 hd).trans hmt⟩,
        hp,fun hh => ha p hh hd⟩
    · rintro ⟨hm,hs'⟩
      exact ⟨hm,fun p hp hd => (Finset.mem_filter.mp (hs' p (hs0 p hp) hd)).2.2 hp⟩
  rw [he]
  simpa only [Real.rpow_neg_one] using weighted_count_upper S hs (r := -1) (by norm_num) t

end BalancedPrimeMass
end

/- Tilt -/
section
open scoped BigOperators
namespace BalancedPrimeMass

noncomputable def tiltedProduct (s : Finset ℕ) (r : ℝ) := ∏ p∈s, (1-(p : ℝ)^r)⁻¹

private theorem exp_sub_one_le_mul_exp (v : ℝ) :
    Real.exp v - 1 ≤ v*Real.exp v := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

theorem tiltedProduct_le (s : Finset ℕ) {δ : ℝ} (hδ : 0≤δ) (hδ' : δ ≤ 1/2)
    (hs : ∀ p∈s, Nat.Prime p) (hscale : ∀ p∈s, δ * Real.log p ≤ 1) :
    tiltedProduct s (-1+δ) ≤
      tiltedProduct s (-1) * Real.exp
        (Real.exp 1 / (1-(2 : ℝ)^(-(1/2 : ℝ))) * δ * ∑ p∈s, Real.log p / p) := by
  let c := 1-(2 : ℝ)^(-(1/2 : ℝ))
  have hc : 0<c := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let C := Real.exp 1 / c
  change _ ≤ tiltedProduct s (-1)*Real.exp (C*δ*∑ p∈s,Real.log p / p)
  rw [Finset.mul_sum,Real.exp_sum]
  unfold tiltedProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (hs p hp).one_lt) (by linarith)).le)
  · intro p hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast (hs p hp).pos
    have hp2 : (2:ℝ)≤p := by exact_mod_cast (hs p hp).two_le
    have hpl : 0≤Real.log p := Real.log_nonneg (by linarith)
    have ha : c ≤ 1-(p:ℝ)^(-1+δ) := by
      dsimp [c]
      have h1 : (p:ℝ)^(-1+δ) ≤ (p:ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hp2 (by norm_num : -(1/2:ℝ)≤0)
      linarith
    have hv : 0 ≤ δ*Real.log p := mul_nonneg hδ hpl
    have hbase : 0 < 1-(p:ℝ)^(-1:ℝ) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
    have H := exp_sub_one_le_mul_exp (δ*Real.log p)
    have he : Real.exp (δ*Real.log p) ≤ Real.exp 1 := Real.exp_le_exp.mpr (hscale p hp)
    have hd :
        (p:ℝ)^(-1+δ)-(p:ℝ)^(-1:ℝ) ≤ Real.exp 1 * δ * (Real.log p / p) := by
      rw [Real.rpow_add hp0,Real.rpow_neg_one,Real.rpow_def_of_pos hp0, mul_comm (Real.log p) δ]
      calc
        _ = (p:ℝ)⁻¹*(Real.exp (δ*Real.log p)-1) := by ring
        _ ≤ (p:ℝ)⁻¹*(δ*Real.log p*Real.exp (δ*Real.log p)) :=
          mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hp0.le)
        _ ≤ (p:ℝ)⁻¹*(δ*Real.log p*Real.exp 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hv) (inv_nonneg.mpr hp0.le)
        _ = _ := by ring
    have hnum : 0≤Real.exp 1 * δ * (Real.log p / p) := by positivity
    have hc0 : 0<1-(p:ℝ)^(-1+δ) := hc.trans_le ha
    have hddiv : (((p:ℝ)^(-1+δ)-(p:ℝ)^(-1:ℝ))/(1-(p:ℝ)^(-1+δ))) ≤ C*δ*(Real.log p / p) := by
      calc
        _ ≤ (Real.exp 1*δ*(Real.log p/p))/(1-(p:ℝ)^(-1+δ)) :=
          div_le_div_of_nonneg_right hd hc0.le
        _ ≤ (Real.exp 1*δ*(Real.log p/p))/c := div_le_div_of_nonneg_left hnum hc ha
        _ = _ := by dsimp [C]; ring
    have hr : (1-(p:ℝ)^(-1:ℝ))/(1-(p:ℝ)^(-1+δ)) ≤ Real.exp (C*δ*(Real.log p/p)) := by
      calc
        _ = 1+(((p:ℝ)^(-1+δ)-(p:ℝ)^(-1:ℝ))/(1-(p:ℝ)^(-1+δ))) := by
          field_simp
          <;> ring
        _ ≤ 1+C*δ*(Real.log p/p) := by linarith
        _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (C*δ*(Real.log p/p))
    have hh := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hbase.le)
    calc
      _ = (1-(p:ℝ)^(-1:ℝ))⁻¹*((1-(p:ℝ)^(-1:ℝ))/(1-(p:ℝ)^(-1+δ))) := by
        rw [← mul_div_assoc,inv_mul_cancel₀ hbase.ne',one_div]
      _ ≤ _ := hh


open scoped Classical in
theorem smooth_harmonic_tail (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p)
    {δ : ℝ} (hd : 0≤δ) (hd' : δ<1) {x : ℕ} (hx : 0<x) :
    tiltedProduct s (-1) -
      (∑ n∈(Finset.Icc 1 x).filter (Supported (fun p => p∈s)), (n : ℝ)^(-1:ℝ)) ≤
    (x : ℝ)^(-δ) * tiltedProduct s (-1+δ) := by
  classical
  let T := (Finset.Icc 1 x).filter (Supported (fun p => p∈s))
  let f : {n // n∈T} ↪ Nat.factoredNumbers s :=
    ⟨fun n => ⟨n.val, Nat.mem_factoredNumbers'.mpr (Finset.mem_filter.mp n.prop).2⟩,
      fun a b h => Subtype.ext (congrArg (fun u : Nat.factoredNumbers s => u.val) h)⟩
  let F := T.attach.map f
  let a (n : Nat.factoredNumbers s) := ((n : ℕ) : ℝ)^(-1:ℝ)
  let b (n : Nat.factoredNumbers s) := ((n : ℕ) : ℝ)^(-1+δ)
  have ha : HasSum a (tiltedProduct s (-1)) := finite_prime_series s hs (by norm_num)
  have hb : HasSum b (tiltedProduct s (-1+δ)) := finite_prime_series s hs (by linarith)
  have hs1 : (∑ n∈F,a n) = ∑ n∈T,(n:ℝ)^(-1:ℝ) := by
    change (∑ n∈T.attach.map f,a n) = _
    rw [Finset.sum_map]
    change (∑ n∈T.attach, ((n : ℕ):ℝ)^(-1:ℝ)) = _
    rw [Finset.sum_attach T (fun n : ℕ => (n:ℝ)^(-1:ℝ))]
  have he := ha.summable.sum_add_tsum_subtype_compl F
  rw [ha.tsum_eq,hs1] at he
  change tiltedProduct s (-1) - (∑ n∈T,(n:ℝ)^(-1:ℝ)) ≤ _
  rw [← he,add_sub_cancel_left]
  change (∑' n : {n : Nat.factoredNumbers s // n ∉ F},a n.val) ≤ _
  have hf {n : Nat.factoredNumbers s} (hn : n∉F) : x < n.val := by
    by_contra! h
    have hmem : n.val∈T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero n.prop.1,h⟩,Nat.mem_factoredNumbers'.mp n.prop⟩
    exact hn (Finset.mem_map.mpr ⟨⟨n.val,hmem⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩)
  have point (n : {n : Nat.factoredNumbers s // n ∉ F}) :
      a n.val ≤ (x:ℝ)^(-δ) * b n.val := by
    have hnpos : (0:ℝ)<(n.val.val : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero n.val.prop.1
    have h1 : (n.val.val:ℝ)^(-δ) ≤ (x:ℝ)^(-δ) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hx)
        (by exact_mod_cast (hf n.prop).le) (by linarith)
    dsimp [a,b]
    calc
      _ = (n.val.val:ℝ)^(-δ)*(n.val.val:ℝ)^(-1+δ) := by
        rw [← Real.rpow_add hnpos,show -δ+(-1+δ)=(-1:ℝ) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsa : Summable (fun n : {n : Nat.factoredNumbers s // n ∉ F} => a n.val) :=
    ha.summable.comp_injective Subtype.val_injective
  have hsb : Summable (fun n : {n : Nat.factoredNumbers s // n ∉ F} => b n.val) :=
    hb.summable.comp_injective Subtype.val_injective
  refine (hsa.tsum_le_tsum point (hsb.mul_left _)).trans ?_
  rw [hsb.tsum_mul_left,← hb.tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← hb.summable.sum_add_tsum_subtype_compl F]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => by dsimp [b]; positivity)

end BalancedPrimeMass
end

/- Sandwich -/
section
open scoped BigOperators
namespace BalancedPrimeMass

def primeRangeCount (z n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ z<p)).card

open scoped Classical in
theorem count_q_cofactor (s : Finset ℕ) {x z : ℕ}
    (hxs : x≤z*z) (hs : ∀ p∈s, p≤z) :
    ((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card =
    ((Finset.Icc 1 x).filter (Supported (fun p => p∈s))).card +
      ∑ m∈(Finset.Icc 1 (x/(z+1))).filter (Supported (fun p => p∈s)),
        primeRangeCount z (x/m) := by
  rw [count_mixed hxs hs, swap_large_prime_sum]
  rfl

open scoped Classical in
theorem count_r_cofactor (s : Finset ℕ) {x z : ℕ}
    (hxs : x≤z*z) (hs : ∀ p∈s, Nat.Prime p ∧ p≤z) :
    ((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card +
      (∑ m∈(Finset.Icc 1 (x/(z+1))).filter (Avoid s), primeRangeCount z (x/m)) =
      ((Finset.Icc 1 x).filter (Avoid s)).card := by
  unfold primeRangeCount
  rw [← swap_large_prime_sum]
  exact count_complement s hxs hs

open scoped Classical in
theorem q_sandwich (s : Finset ℕ) {x z u : ℕ} (hxs : x≤z*z)
    (hs : ∀ p∈s, Nat.Prime p ∧ p≤z) (hu : u≤x/(z+1))
    {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (upper : ∀ m∈Finset.Icc 1 (x/(z+1)), (primeRangeCount z (x/m) : ℝ) ≤ a/m)
    (lower : ∀ m∈Finset.Icc 1 u, b/m-c ≤ (primeRangeCount z (x/m) : ℝ)) :
    let Q := (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card : ℝ)
    let U := tiltedProduct s (-1)
    (b*(∑ m∈(Finset.Icc 1 u).filter (Supported (fun p => p∈s)), (m:ℝ)⁻¹) - c*u ≤ Q) ∧
      Q ≤ ((Finset.Icc 1 x).filter (Supported (fun p => p∈s))).card + a*U := by
  classical
  dsimp only
  constructor
  · rw [count_q_cofactor s hxs (fun p hp => (hs p hp).2),Nat.cast_add,Nat.cast_sum]
    let T := (Finset.Icc 1 u).filter (Supported (fun p => p∈s))
    let W := (Finset.Icc 1 (x/(z+1))).filter (Supported (fun p => p∈s))
    have hTW : T ⊆ W := by
      intro m hm
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1,hm2.trans hu⟩,h2⟩
    have hTc : T.card ≤ u := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have ht := Finset.sum_le_sum (fun m (hm : m∈T) => lower m (Finset.mem_filter.mp hm).1)
    have hW : (∑ m∈T, (primeRangeCount z (x/m) : ℝ)) ≤
      ∑ m∈W,(primeRangeCount z (x/m) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTW (by intros; positivity)
    have hct : c*(T.card:ℝ) ≤ c*u := mul_le_mul_of_nonneg_left (by exact_mod_cast hTc) hc
    have ht' : b * (∑ m∈T,(m:ℝ)⁻¹)-c*T.card ≤ ∑ m∈T,(primeRangeCount z (x/m) : ℝ) := by
      simpa only [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
        div_eq_mul_inv,mul_comm (T.card:ℝ) c] using ht
    change b*(∑ m∈T,(m:ℝ)⁻¹)-c*u ≤ (_ : ℝ)+∑ m∈W,(primeRangeCount z (x/m) : ℝ)
    have h0 : 0≤ (((Finset.Icc 1 x).filter (Supported (fun p => p∈s))).card : ℝ) := by positivity
    linarith only [ht',hW,hct,h0]
  · rw [count_q_cofactor s hxs (fun p hp => (hs p hp).2),Nat.cast_add,Nat.cast_sum]
    apply add_le_add_right
    refine (Finset.sum_le_sum (fun m hm => upper m (Finset.mem_filter.mp hm).1)).trans ?_
    simp_rw [div_eq_mul_inv,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ ha
    simpa only [tiltedProduct,Real.rpow_neg_one] using
      weighted_count_upper s (fun p hp => (hs p hp).1) (r := -1) (by norm_num) (x/(z+1))

open scoped Classical in
theorem r_large_removal (s : Finset ℕ) (x z : ℕ) (hs : ∀ p∈s, Nat.Prime p)
    {a : ℝ} (ha : 0≤a)
    (upper : ∀ m∈Finset.Icc 1 (x/(z+1)), (primeRangeCount z (x/m) : ℝ)≤a/m) :
    (∑ m∈(Finset.Icc 1 (x/(z+1))).filter (Avoid s), (primeRangeCount z (x/m) : ℝ)) ≤
      a * ∏ p∈((Finset.Icc 1 (x/(z+1))).filter (fun p => Nat.Prime p ∧ p∉s)), (1-(p:ℝ)⁻¹)⁻¹ := by
  refine (Finset.sum_le_sum (fun m hm => upper m (Finset.mem_filter.mp hm).1)).trans ?_
  simp_rw [div_eq_mul_inv,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (avoidance_harmonic_bound s hs (x/(z+1))) ha

end BalancedPrimeMass
end

/- PrimeWindow -/
section
open scoped BigOperators
namespace BalancedPrimeMass

theorem primeRangeCount_eq (z n : ℕ) (h : z ≤ n) :
    primeRangeCount z n = Nat.primeCounting n - Nat.primeCounting z := by
  have he : (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ z < p) =
      Nat.primesLE n \ Nat.primesLE z := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hn⟩, hp, hz⟩
      exact ⟨⟨hn, hp⟩, fun h => (not_le_of_gt hz) h.1⟩
    · rintro ⟨⟨hn, hp⟩, hz⟩
      exact ⟨⟨hp.one_le, hn⟩, hp, lt_of_not_ge (fun he => hz ⟨he, hp⟩)⟩
  unfold primeRangeCount
  rw [he, Finset.card_sdiff_of_subset (Nat.primesLE_mono h)]
  simp

theorem prime_window_bounds {x z u : ℕ} (hz : 1 < z) (hu : u ≤ x/(z+1)) (hzx : z ≤ x)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    (∀ m∈Finset.Icc 1 (x/(z+1)),
      (primeRangeCount z (x/m):ℝ) ≤ ((1+ε)*x/Real.log z)/m) ∧
    (∀ m∈Finset.Icc 1 u,
      ((1-ε)*((x:ℝ)-u)/Real.log x)/m - Nat.primeCounting z ≤
        (primeRangeCount z (x/m):ℝ)) := by
  have hlogz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hlogx : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hz.trans_le hzx)
  have hmdata (m : ℕ) (hm : m ∈ Finset.Icc 1 (x/(z+1))) :
      0 < (m:ℝ) ∧ z ≤ x/m ∧ x/m ≤ x := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hm0 : 0 < m := hm1
    have hprod : m*(z+1) ≤ x := (Nat.le_div_iff_mul_le (by omega)).mp hm2
    exact ⟨by exact_mod_cast hm0,
      (Nat.le_div_iff_mul_le hm0).mpr (by nlinarith), Nat.div_le_self ..⟩
  have hcount (n : ℕ) (h : z ≤ n) :
      (primeRangeCount z n : ℝ) = (Nat.primeCounting n:ℝ) - Nat.primeCounting z := by
    rw [primeRangeCount_eq z n h, Nat.cast_sub (Nat.monotone_primeCounting h)]
  constructor
  · intro m hm
    obtain ⟨hm0, hmn, hnx⟩ := hmdata m hm
    have hlog : Real.log (z:ℝ) ≤ Real.log ((x/m:ℕ):ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn)
    have hnf : ((x/m:ℕ):ℝ) ≤ (x:ℝ)/m := (le_div_iff₀ hm0).mpr (by
      exact_mod_cast Nat.div_mul_le_self x m)
    have hh := (pnt (x/m) hmn hnx).2
    calc
      _ ≤ (Nat.primeCounting (x/m):ℝ) := by rw [hcount _ hmn]; exact sub_le_self _ (by positivity)
      _ ≤ _ := hh.trans (calc
        _ ≤ (1+ε)*((x/m:ℕ):ℝ)/Real.log z :=
          div_le_div_of_nonneg_left (by positivity) hlogz hlog
        _ ≤ (1+ε)*((x:ℝ)/m)/Real.log z :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnf (by positivity)) hlogz.le
        _ = _ := by ring)
  · intro m hm
    obtain ⟨hm1, hmu⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hm0, hmn, hnx⟩ := hmdata m (Finset.mem_Icc.mpr ⟨hm1, hmu.trans hu⟩)
    have hlog : Real.log ((x/m:ℕ):ℝ) ≤ Real.log (x:ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < x/m by omega)) (by exact_mod_cast hnx)
    have hlogn : 0 < Real.log ((x/m:ℕ):ℝ) := Real.log_pos (by exact_mod_cast hz.trans_le hmn)
    have hnf : ((x:ℝ)-u)/m ≤ ((x/m:ℕ):ℝ) := by
      apply (div_le_iff₀ hm0).mpr
      have hrem := Nat.mod_lt x (show 0<m from hm1)
      have heq := Nat.mod_add_div x m
      have hrem' : ((x%m:ℕ):ℝ) ≤ u := by exact_mod_cast hrem.le.trans hmu
      have heq' : ((x%m:ℕ):ℝ) + (m:ℝ)*((x/m:ℕ):ℝ) = x := by exact_mod_cast heq
      linarith
    rw [hcount _ hmn]
    apply sub_le_sub_right
    calc
      _ = (1-ε)*(((x:ℝ)-u)/m)/Real.log x := by ring
      _ ≤ (1-ε)*((x/m:ℕ):ℝ)/Real.log x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnf (sub_nonneg.mpr he')) hlogx.le
      _ ≤ (1-ε)*((x/m:ℕ):ℝ)/Real.log ((x/m:ℕ):ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he') (by positivity)) hlogn hlog
      _ ≤ _ := (pnt (x/m) hmn hnx).1

end BalancedPrimeMass
end

/- QExplicit -/
section
open scoped BigOperators
namespace BalancedPrimeMass

open scoped Classical in
theorem q_explicit_prime_window (s : Finset ℕ) {x z u : ℕ} (hz : 1 < z) (hzx : z ≤ x)
    (hxs : x ≤ z*z) (hu : u ≤ x/(z+1)) (hu0 : 0 < u)
    (hs : ∀ p∈s, Nat.Prime p ∧ p≤z)
    {ε δ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    let Q := (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card : ℝ)
    let U := tiltedProduct s (-1)
    let V := tiltedProduct s (-1+δ)
    let a := (1+ε)*x/Real.log z
    let b := (1-ε)*((x:ℝ)-u)/Real.log x
    b*(U-(u:ℝ)^(-δ)*V)-(Nat.primeCounting z:ℝ)*u ≤ Q ∧
    Q ≤ (x:ℝ)^(1-δ)*V+a*U := by
  classical
  dsimp only
  have hx0 : 0 < x := by omega
  have hux : u ≤ x := hu.trans (Nat.div_le_self ..)
  have ha : 0 ≤ (1+ε)*(x:ℝ)/Real.log z :=
    div_nonneg (by positivity) (Real.log_pos (by exact_mod_cast hz)).le
  have hb : 0 ≤ (1-ε)*((x:ℝ)-u)/Real.log x :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr (by exact_mod_cast hux)))
      (Real.log_pos (by exact_mod_cast hz.trans_le hzx)).le
  have hc : 0 ≤ (Nat.primeCounting z:ℝ) := by positivity
  obtain ⟨up,lo⟩ := prime_window_bounds hz hu hzx he he' pnt
  obtain ⟨l,h⟩ := q_sandwich s hxs hs hu ha hb hc up lo
  have htail := smooth_harmonic_tail s (fun p hp => (hs p hp).1) hd hd' hu0
  simp only [Real.rpow_neg_one] at htail
  have hrank := rankin_count s (fun p hp => (hs p hp).1) (sub_pos.mpr hd') hx0
  rw [show -(1-δ) = -1+δ by ring] at hrank
  exact ⟨(sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith only [htail]) hb) _).trans l,
    h.trans (add_le_add_left hrank _)⟩

end BalancedPrimeMass

namespace BalancedPrimeMass
open scoped BigOperators
open scoped Classical in
theorem r_explicit_prime_window (s : Finset ℕ) {x z : ℕ} (hz : 1 < z) (hzx : z ≤ x)
    (hxs : x ≤ z*z) (hs : ∀ p∈s, Nat.Prime p ∧ p≤z) (k : ℕ)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    let R := (((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card : ℝ)
    let E : ℝ := (∑ j∈Finset.range (k+1), (s.card.choose j : ℝ)) +
      2*x*((∑ p∈s, (1 : ℝ)/p)^(k+1) / ((k+1).factorial : ℝ))
    |R - x * ∏ p∈s, (1-(p:ℝ)⁻¹)| ≤ E + ((1+ε)*x/Real.log z) *
      ∏ p∈((Finset.Icc 1 (x/(z+1))).filter (fun p => Nat.Prime p ∧ p∉s)), (1-(p:ℝ)⁻¹)⁻¹ := by
  classical
  dsimp only
  let A := (((Finset.Icc 1 x).filter (Avoid s)).card : ℝ)
  let R := (((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card : ℝ)
  let W := (∑ m∈(Finset.Icc 1 (x/(z+1))).filter (Avoid s), (primeRangeCount z (x/m) : ℝ))
  let M := (x:ℝ) * ∏ p∈s, (1-(p:ℝ)⁻¹)
  let E : ℝ := (∑ j∈Finset.range (k+1), (s.card.choose j : ℝ)) +
      2*x*((∑ p∈s, (1 : ℝ)/p)^(k+1) / ((k+1).factorial : ℝ))
  have heq : R+W=A := by
    dsimp [R,W,A]
    exact_mod_cast count_r_cofactor s hxs hs
  have havoid : |A-M| ≤ E := by
    have h := Rat.cast_le (K := ℝ).2 (uniform_avoidance_error s (fun p hp => (hs p hp).1) x k)
    have hf : (Finset.Icc 1 x).filter (Avoid s) = (Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬p ∣ n) := by
      ext n
      simp [Avoid, Finset.mem_filter]
    dsimp only [A]
    rw [hf]
    simpa [M,E,euler,Rat.cast_abs,Rat.cast_sum,Rat.cast_prod,one_div] using h
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ha : 0 ≤ (1+ε)*(x:ℝ)/Real.log z :=
    div_nonneg (by positivity) (Real.log_pos (by exact_mod_cast hz)).le
  have hup := (prime_window_bounds (u := 0) hz (Nat.zero_le _) hzx he he' pnt).1
  have hrem := r_large_removal s x z (fun p hp => (hs p hp).1) ha hup
  change |R-M| ≤ E+_
  rw [show R-M = (A-M)+(-W) by linarith only [heq]]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg hW]
  exact add_le_add havoid hrem

end BalancedPrimeMass
end

/- Normalize -/
section
open scoped BigOperators
namespace BalancedPrimeMass

theorem euler_factor_pos {p : ℕ} (hp : Nat.Prime p) : 0 < 1-(p:ℝ)⁻¹ := by
  have hn : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hn)

theorem product_pos_of_primes (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) :
    0 < tiltedProduct s (-1) := by
  unfold tiltedProduct
  simp_rw [Real.rpow_neg_one]
  exact Finset.prod_pos (fun p hp => inv_pos.mpr (euler_factor_pos (hs p hp)))

theorem reciprocal_euler_product (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) :
    (∏ p∈s, (1-(p:ℝ)⁻¹)) * tiltedProduct s (-1) = 1 := by
  simp only [tiltedProduct,Real.rpow_neg_one]
  rw [Finset.prod_inv_distrib]
  exact mul_inv_cancel₀ (Finset.prod_pos (fun p hp => euler_factor_pos (hs p hp))).ne'

theorem complementary_euler_product (s : Finset ℕ) (t : ℕ)
    (hs : ∀ p∈s, Nat.Prime p ∧ p≤t) :
    tiltedProduct s (-1) *
      (∏ p∈((Finset.Icc 1 t).filter (fun p => Nat.Prime p ∧ p∉s)), (1-(p:ℝ)⁻¹)⁻¹) =
    tiltedProduct (Nat.primesLE t) (-1) := by
  have hsub : s ⊆ Nat.primesLE t := fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2,(hs p hp).1⟩
  have heq : (Finset.Icc 1 t).filter (fun p => Nat.Prime p ∧ p∉s) = Nat.primesLE t \ s := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_Icc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,ht⟩,hp,hn⟩
      exact ⟨⟨ht,hp⟩,hn⟩
    · rintro ⟨⟨ht,hp⟩,hn⟩
      exact ⟨⟨hp.one_le,ht⟩,hp,hn⟩
  rw [heq]
  simp only [tiltedProduct,Real.rpow_neg_one]
  rw [mul_comm,Finset.prod_sdiff hsub]

open scoped Classical in
theorem r_normalized (s : Finset ℕ) {x z : ℕ} (hz : 1 < z) (hzx : z ≤ x)
    (hxs : x ≤ z*z) (hs : ∀ p∈s, Nat.Prime p ∧ p≤z) (k : ℕ)
    (hst : ∀ p∈s, p ≤ x/(z+1)) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    let R := (((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card : ℝ)
    let E : ℝ := (∑ j∈Finset.range (k+1), (s.card.choose j : ℝ)) +
      2*x*((∑ p∈s, (1 : ℝ)/p)^(k+1) / ((k+1).factorial : ℝ))
    let U := tiltedProduct s (-1)
    |R*U/x-1| ≤ E*U/x+(1+ε)/Real.log z * tiltedProduct (Nat.primesLE (x/(z+1))) (-1) := by
  classical
  dsimp only
  let R := (((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card : ℝ)
  let U := tiltedProduct s (-1)
  let E : ℝ := (∑ j∈Finset.range (k+1), (s.card.choose j : ℝ)) +
    2*x*((∑ p∈s, (1 : ℝ)/p)^(k+1) / ((k+1).factorial : ℝ))
  let M := ∏ p∈s, (1-(p:ℝ)⁻¹)
  let W := ∏ p∈((Finset.Icc 1 (x/(z+1))).filter (fun p => Nat.Prime p ∧ p∉s)), (1-(p:ℝ)⁻¹)⁻¹
  have hx : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hU : 0 < U := product_pos_of_primes s (fun p hp => (hs p hp).1)
  have hM : M * U = 1 := reciprocal_euler_product s (fun p hp => (hs p hp).1)
  have hW : U * W = tiltedProduct (Nat.primesLE (x/(z+1))) (-1) :=
    complementary_euler_product s _ (fun p hp => ⟨(hs p hp).1,hst p hp⟩)
  have h : |R-x*M| ≤ E + ((1+ε)*(x:ℝ)/Real.log z)*W :=
    r_explicit_prime_window s hz hzx hxs hs k he he' pnt
  change |R*U/x-1| ≤ E*U/x+_
  rw [show R*U/x-1 = (R-x*M)*(U/x) by
    rw [sub_mul,show (x:ℝ)*M*(U/x) = 1 by calc
      _ = M*U := by field_simp
      _ = 1 := hM]
    ring,abs_mul,abs_of_nonneg (div_nonneg hU.le hx.le), ← hW]
  refine (mul_le_mul_of_nonneg_right h (div_nonneg hU.le hx.le)).trans ?_
  have eh : (E + (1+ε)*(x:ℝ)/Real.log z*W)*(U/x) =
      E*U/x+(1+ε)/Real.log z*(U*W) := by
    have hlog : Real.log (z:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hz)).ne'
    field_simp
  exact eh.le

end BalancedPrimeMass
end

/- QNormalize -/
section
open scoped BigOperators
namespace BalancedPrimeMass
open scoped Classical in
theorem q_normalized (s : Finset ℕ) {x z u : ℕ} (hz : 1 < z) (hzx : z ≤ x)
    (hxs : x ≤ z*z) (hu : u ≤ x/(z+1)) (hu0 : 0 < u)
    (hs : ∀ p∈s, Nat.Prime p ∧ p≤z)
    {ε δ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    let Q := (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card : ℝ)
    let U := tiltedProduct s (-1)
    let V := tiltedProduct s (-1+δ)
    let A := (1+ε)*(Real.log x/Real.log z)
    let B := (1-ε)*(1-(u:ℝ)/x)
    B*(1-(u:ℝ)^(-δ)*(V/U)) - (Nat.primeCounting z:ℝ)*u*Real.log x/(x*U) ≤
      Q*Real.log x/(x*U) ∧
    Q*Real.log x/(x*U) ≤ A + Real.log x*((x:ℝ)^(-δ))*(V/U) := by
  classical
  dsimp only
  let Q := (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card : ℝ)
  let U := tiltedProduct s (-1)
  let V := tiltedProduct s (-1+δ)
  let a := (1+ε)*(x:ℝ)/Real.log z
  let b := (1-ε)*((x:ℝ)-u)/Real.log x
  let B := (1-ε)*(1-(u:ℝ)/x)
  have hx : (0:ℝ) < x := by exact_mod_cast (show 0<x by omega)
  have hU : 0 < U := product_pos_of_primes s (fun p hp => (hs p hp).1)
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hz.trans_le hzx)
  have hz' : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hm : 0 ≤ Real.log (x:ℝ)/((x:ℝ)*U) := by positivity
  have hpow : (x:ℝ)^(1-δ) = x*(x:ℝ)^(-δ) := by
    rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one]
  obtain ⟨lo,up⟩ := q_explicit_prime_window s hz hzx hxs hu hu0 hs he he' hd hd' pnt
  have lo' := mul_le_mul_of_nonneg_right lo hm
  have up' := mul_le_mul_of_nonneg_right up hm
  have hQ : Q*Real.log (x:ℝ)/((x:ℝ)*U) = Q*(Real.log (x:ℝ)/((x:ℝ)*U)) := by ring
  rw [← hQ] at lo' up'
  constructor
  · refine le_trans (le_of_eq ?_) lo'
    change B*(1-(u:ℝ)^(-δ)*(V/U)) - _ =
      (b*(U-(u:ℝ)^(-δ)*V)-(Nat.primeCounting z:ℝ)*u) * _
    dsimp only [B,b,U,V]
    field_simp [hx.ne',hl.ne',hz'.ne',(show tiltedProduct s (-1) ≠ 0 from hU.ne')]
    <;> ring
  · refine le_trans up' (le_of_eq ?_)
    change ((x:ℝ)^(1-δ)*V+a*U)*_ = _
    rw [hpow]
    dsimp only [a,U,V]
    field_simp [hx.ne',hl.ne',hz'.ne',(show tiltedProduct s (-1) ≠ 0 from hU.ne')]
    <;> ring

end BalancedPrimeMass
end

/- RelativeTerms -/
section
open scoped BigOperators
namespace BalancedPrimeMass

theorem product_one_le (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) :
    1 ≤ tiltedProduct s (-1) := by
  unfold tiltedProduct
  simp_rw [Real.rpow_neg_one]
  apply Finset.one_le_prod
  intro p hp
  have h0 := euler_factor_pos (hs p hp)
  rw [← one_div]
  apply (le_div_iff₀ h0).mpr
  have hh : 0 ≤ (p:ℝ)⁻¹ := by positivity
  linarith

theorem tilt_ratio_le_of_logmoment (s : Finset ℕ)
    {δ M : ℝ} (hd : 0≤δ) (hd' : δ≤1/2)
    (hs : ∀ p∈s, Nat.Prime p) (hscale : ∀ p∈s, δ*Real.log p ≤ 1)
    (hM : δ*(∑ p∈s, Real.log p/p) ≤ M) :
    tiltedProduct s (-1+δ) / tiltedProduct s (-1) ≤
      Real.exp (Real.exp 1/(1-(2:ℝ)^(-(1/2:ℝ)))*M) := by
  let C := Real.exp 1/(1-(2:ℝ)^(-(1/2:ℝ)))
  have hC : 0 ≤ C := by
    apply div_nonneg (Real.exp_pos _).le
    exact sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
  have hU := product_pos_of_primes s hs
  apply (div_le_iff₀ hU).mpr
  have ht := tiltedProduct_le s hd hd' hs hscale
  rw [mul_assoc] at ht
  rw [mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM hC)) hU.le)

end BalancedPrimeMass
end

/- RealScales -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem rpow_mul_stretched_decay {c d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    Tendsto (fun L : ℝ => L^c * Real.exp (-b*L^d)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c/d) b hb).comp
    (tendsto_rpow_atTop hd)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  change (L^d)^(c/d) * Real.exp (-b*L^d) = L^c * Real.exp (-b*L^d)
  rw [← Real.rpow_mul hL,show d*(c/d)=c by field_simp]

theorem stretched_decay_q {α β : ℝ} (hαβ : α<β) (hβ : β<1) :
    Tendsto (fun L : ℝ => L * Real.exp (-L^(1-α))) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ => Real.exp (-(1/2:ℝ)*L^(β-α))) atTop (𝓝 0) := by
  constructor
  · simpa only [Real.rpow_one,neg_one_mul] using
      (rpow_mul_stretched_decay (c := 1) (d := 1-α) (b := 1) (by linarith) (by norm_num))
  · simpa only [Real.rpow_zero,one_mul] using
      (rpow_mul_stretched_decay (c := 0) (d := β-α) (b := 1/2) (sub_pos.mpr hαβ) (by norm_num))

theorem sublinear_log_ratio {β : ℝ} (hβ : β<1) :
    Tendsto (fun L : ℝ => L^β/L) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0<1-β by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change L^(-(1-β)) = L^β/L
  rw [show -(1-β)=β-1 by ring,Real.rpow_sub hL,Real.rpow_one]

theorem gap_log_ratio {β : ℝ} (hβ : β<1) :
    Tendsto (fun L : ℝ => L/(L-L^β)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub (sublinear_log_ratio hβ)) (by norm_num)
  have h' : Tendsto (fun L : ℝ => 1/(1-L^β/L)) atTop (𝓝 1) := by
    change Tendsto (fun L : ℝ => 1/(1-L^β/L)) atTop (𝓝 (1/(1-0))) at h
    simpa only [sub_zero,div_one] using h
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
  have h0 : 0<L := by linarith
  have hpow : L^β<L := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hL hβ
  have hden : L-L^β ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpow)
  have hden' : 1-L^β/L ≠ 0 := by
    apply sub_ne_zero.mpr
    exact ne_of_gt ((div_lt_iff₀ h0).mpr (by simpa using hpow))
  field_simp
  <;> ring

theorem exp_sublinear_minus_linear {β c : ℝ} (hβ : β<1) (hc : 0<c) :
    Tendsto (fun L : ℝ => Real.exp (L^β-c*L)) atTop (𝓝 0) := by
  have ht := sublinear_log_ratio hβ
  have he := (tendsto_order.1 ht).2 (c/2) (by linarith)
  have hm := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (r := c/2) (by linarith) tendsto_id))
  apply squeeze_zero' (Eventually.of_forall (fun _ => (Real.exp_pos _).le)) _ hm
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with L h hL
  apply Real.exp_le_exp.mpr
  have hn := (div_lt_iff₀ hL).mp h
  change L^β-c*L ≤ -(c/2*L)
  linarith only [hn]

end BalancedPrimeMass
end

/- FloorLimits -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem floor_ratio_limit :
    Tendsto (fun a : ℝ => (⌊a⌋₊:ℝ)/a) atTop (𝓝 1) := by
  have hm : Tendsto (fun a : ℝ => 1-1/a) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa only [sub_zero,one_div] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    have h := Nat.lt_floor_add_one a
    have he : 1-1/a = (a-1)/a := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [h]) ha.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    exact (div_le_iff₀ ha).mpr (by simpa using Nat.floor_le ha.le)

theorem floor_log_error_limit :
    Tendsto (fun a : ℝ => Real.log (⌊a⌋₊:ℝ)-Real.log a) atTop (𝓝 0) := by
  have h := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp floor_ratio_limit
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with a ha
  have hf : (0:ℝ)<⌊a⌋₊ := by
    have h := Nat.lt_floor_add_one a
    linarith
  have ha' : 0<a := by linarith
  exact Real.log_div hf.ne' ha'.ne'

theorem floor_exp_log_error_limit {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun L : ℝ => Real.log (⌊Real.exp (g L)⌋₊:ℝ)-g L) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.log_exp] using
    floor_log_error_limit.comp (Real.tendsto_exp_atTop.comp hg)

end BalancedPrimeMass
end

/- SieveLimits -/
section
open scoped BigOperators
open Filter Topology
namespace BalancedPrimeMass

theorem coefficient_floor_bound (n k : ℕ) :
    (∑ j∈Finset.range (k+1), (n.choose j:ℝ)) ≤ (k+1:ℝ)*(max (1:ℝ) n)^k := by
  calc
    _ ≤ ∑ _j∈Finset.range (k+1), (max (1:ℝ) n)^k := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj
      exact (show (n.choose j:ℝ) ≤ (n:ℝ)^j by exact_mod_cast Nat.choose_le_pow n j).trans
        ((pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
           (pow_le_pow_right₀ (le_max_left _ _) hjk))
    _ = _ := by simp [nsmul_eq_mul]

theorem factorial_tail_exp_bound {h : ℝ} (hh : 0≤h) (k : ℕ) :
    h^k/(k.factorial:ℝ) ≤ Real.exp (2*h)/(2:ℝ)^k := by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^k)).mpr
  rw [div_mul_eq_mul_div,← mul_pow]
  simpa only [mul_comm h (2:ℝ)] using Real.pow_div_factorial_le_exp (2*h) (by positivity) k

theorem polynomial_sublinear_exponential {β c d : ℝ} (hβ : β<1) (hc : 0<c) :
    Tendsto (fun L : ℝ => L^d * Real.exp (L^β-c*L)) atTop (𝓝 0) := by
  have he := (tendsto_order.1 (sublinear_log_ratio hβ)).2 (c/2) (by linarith)
  have hm := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d (c/2) (by linarith)
  apply squeeze_zero' _ _ hm
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    positivity
  · filter_upwards [he,eventually_gt_atTop (0:ℝ)] with L h hL
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL.le _)
    apply Real.exp_le_exp.mpr
    have hn := (div_lt_iff₀ hL).mp h
    change L^β-c*L ≤ -(c/2)*L
    linarith only [hn]

theorem log_harmonic_factorial_tail {η M d : ℝ} (hη : 0<η) (hM : 0≤M)
    (h : ℝ → ℝ) (hh : ∀ᶠ L in atTop, 0≤h L ∧ h L≤M*Real.log L) :
    Tendsto (fun L : ℝ => L^d * (h L)^(⌊L^η⌋₊+1)/( (⌊L^η⌋₊+1).factorial : ℝ))
      atTop (𝓝 0) := by
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hm := rpow_mul_stretched_decay (c := d+2*M) hη hlog
  apply squeeze_zero' _ _ hm
  · filter_upwards [eventually_gt_atTop (0:ℝ),hh] with L hL hhl
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hL.le _) (pow_nonneg hhl.1 _)) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ),hh] with L hL hhl
    let k := ⌊L^η⌋₊+1
    have hk : L^η ≤ (k:ℝ) := by
      dsimp [k]
      exact (Nat.lt_floor_add_one (L^η)).le.trans_eq (by norm_num)
    have hn : 0 < (2:ℝ)^k := by positivity
    have hfac := factorial_tail_exp_bound hhl.1 k
    have hE : Real.exp (2*h L) ≤ L^(2*M) := by
      rw [Real.rpow_def_of_pos hL]
      exact Real.exp_le_exp.mpr (by linarith only [hhl.2])
    have hP : Real.exp (Real.log 2*L^η) ≤ (2:ℝ)^k := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hlog.le)
    have hP0 : 0 < Real.exp (Real.log 2*L^η) := Real.exp_pos _
    have hF : Real.exp (2*h L)/(2:ℝ)^k ≤ L^(2*M)/Real.exp (Real.log 2*L^η) :=
      (div_le_div_of_nonneg_right hE hn.le).trans
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hL.le _) hP0 hP)
    change L^d * (h L)^k/(k.factorial:ℝ) ≤ L^(d+2*M)*Real.exp (-Real.log 2*L^η)
    calc
      _ = L^d * ((h L)^k/(k.factorial:ℝ)) := by ring
      _ ≤ L^d * (L^(2*M)/Real.exp (Real.log 2*L^η)) :=
        mul_le_mul_of_nonneg_left (hfac.trans hF) (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [Real.rpow_add hL, neg_mul, Real.exp_neg]; ring


end BalancedPrimeMass
end

/- FloorCountRate -/
section
open scoped BigOperators
open Filter Topology
namespace BalancedPrimeMass

theorem coefficient_cutoff_bound (n : ℕ) {L α η : ℝ} (hL : 1≤L) (hη : 0≤η)
    (hn : (n:ℝ)≤Real.exp (L^α)) :
    (∑ j∈Finset.range (⌊L^η⌋₊+1), (n.choose j:ℝ)) ≤
       2*L^η*Real.exp (L^(α+η)) := by
  have hL0 : 0<L := by linarith
  let k := ⌊L^η⌋₊
  have hk : (k:ℝ) ≤ L^η := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  have h₀ : (1:ℝ)≤ Real.exp (L^α) := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hn' : max (1:ℝ) n ≤ Real.exp (L^α) := max_le h₀ hn
  have hc : (k+1:ℝ) ≤ 2*L^η := by
    have he : (1:ℝ)≤L^η := Real.one_le_rpow hL hη
    linarith only [hk,he]
  have hpp : (max (1:ℝ) n)^k ≤ Real.exp (L^(α+η)) := by
    refine (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hn' _).trans ?_
    rw [← Real.exp_nat_mul,Real.rpow_add hL0]
    exact Real.exp_le_exp.mpr (by
      rw [mul_comm (L^α) (L^η)]
      exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hL0.le _))
  exact (coefficient_floor_bound n k).trans
    (mul_le_mul hc hpp (by positivity) (by positivity))

end BalancedPrimeMass

open scoped BigOperators
open Filter Topology
namespace BalancedPrimeMass

theorem coefficient_cutoff_limit {α η d : ℝ} (hη : 0≤η) (hαη : α+η<1)
    (n : ℝ → ℕ) (hn : ∀ᶠ L in atTop, (n L:ℝ)≤Real.exp (L^α)) :
    Tendsto (fun L : ℝ => (∑ j∈Finset.range (⌊L^η⌋₊+1), ((n L).choose j:ℝ))*
      L^d / Real.exp L) atTop (𝓝 0) := by
  have ht := (polynomial_sublinear_exponential (d := η+d) hαη (show (0:ℝ)<1 by norm_num)).const_mul 2
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have h1 : (0:ℝ) ≤ ∑ j∈Finset.range (⌊L^η⌋₊+1), ((n L).choose j:ℝ) := by positivity
    exact div_nonneg (mul_nonneg h1 (Real.rpow_nonneg hL.le _)) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1:ℝ),hn] with L hL hnl
    have hL0 : 0<L := by linarith
    have hB := coefficient_cutoff_bound (n L) hL hη hnl
    calc
      _ ≤ (2*L^η*Real.exp (L^(α+η)))*L^d / Real.exp L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hL0.le _))
          (Real.exp_pos _).le
      _ = _ := by
        change _ = 2*(L^(η+d)*Real.exp (L^(α+η)-(1:ℝ)*L))
        rw [one_mul,Real.exp_sub,Real.rpow_add hL0 η d]
        ring

end BalancedPrimeMass
end

/- IntegerScales -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem integer_cutoff_window {x : ℕ} {T : ℝ} (hT : 16≤T) (hx : 4*T*T≤(x:ℝ)) :
    let z := ⌊(x:ℝ)/T⌋₊
    let t := x/(z+1)
    let u := ⌊Real.sqrt T⌋₊
    1<z ∧ z≤x ∧ x≤z*z ∧ 0<u ∧ u≤t ∧
    (x:ℝ)/(2*T) ≤ z ∧ (z:ℝ)≤(x:ℝ)/T ∧
    T/4 ≤ t ∧ (t:ℝ)≤T ∧ Real.sqrt T/2 ≤ u ∧ (u:ℝ) ≤ Real.sqrt T := by
  dsimp only
  let z := ⌊(x:ℝ)/T⌋₊
  let t := x/(z+1)
  let u := ⌊Real.sqrt T⌋₊
  have ht0 : 0<T := by linarith
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le (by positivity) hx
  have hxt : 4*T ≤ (x:ℝ)/T := (le_div_iff₀ ht0).mpr (by linarith only [hx])
  have hq : 4≤(x:ℝ)/T := by linarith only [hxt,hT]
  have hzlo : (x:ℝ)/(2*T)≤z := by
    have h := Nat.div_two_lt_floor (show 1≤(x:ℝ)/T by linarith)
    rw [div_div, mul_comm T] at h
    exact h.le
  have hzup : (z:ℝ)≤(x:ℝ)/T := Nat.floor_le (div_nonneg hx0.le ht0.le)
  have hz01 : (1:ℝ)<z := by
    have h : 2≤(x:ℝ)/(2*T) := (le_div_iff₀ (by positivity)).mpr (by
      have hh := (le_div_iff₀ ht0).mp hq
      linarith only [hh])
    linarith only [h,hzlo]
  have hzle : (z:ℝ)≤x := hzup.trans (by
    apply (div_le_iff₀ ht0).mpr
    nlinarith only [hx0,hT])
  have hzsq : (x:ℝ)≤(z:ℝ)*(z:ℝ) := by
    have h1 := (div_le_iff₀ (by positivity : 0 < 2*T)).mp hzlo
    have h2 : 0≤(z:ℝ) := by positivity
    have h3 : 4*T*T*(x:ℝ) ≤ (x:ℝ)*(x:ℝ) := mul_le_mul_of_nonneg_right hx hx0.le
    have h4 : (x:ℝ)*(x:ℝ) ≤ ((z:ℝ)*(2*T))*((z:ℝ)*(2*T)) :=
      mul_self_le_mul_self hx0.le h1
    apply (le_of_mul_le_mul_right ?_ (show 0<4*T*T by positivity))
    nlinarith only [h3.trans h4]
  have hzz : 0<(z:ℝ)+1 := by positivity
  have hzplusup : (z:ℝ)+1≤2*((x:ℝ)/T) := by linarith only [hzup,hq]
  have hzpluslo : (x:ℝ)/T < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have hquotlo : T/2≤(x:ℝ)/((z:ℝ)+1) := by
    apply (le_div_iff₀ hzz).mpr
    calc
      _ ≤ (T/2)*(2*((x:ℝ)/T)) := mul_le_mul_of_nonneg_left hzplusup (by positivity)
      _ = _ := by field_simp
  have hquotup : (x:ℝ)/((z:ℝ)+1)≤T := by
    apply (div_le_iff₀ hzz).mpr
    have h := (div_lt_iff₀ ht0).mp hzpluslo
    simpa only [mul_comm T] using h.le
  have hcast : t=⌊(x:ℝ)/((z:ℝ)+1)⌋₊ := by
    simpa [t,Nat.cast_add] using (Nat.floor_div_eq_div (K := ℝ) x (z+1)).symm
  have htlo : T/4≤t := by
    have hh := Nat.div_two_lt_floor (show 1≤(x:ℝ)/((z:ℝ)+1) by linarith only [hT,hquotlo])
    rw [hcast]
    linarith only [hh,hquotlo]
  have htup : (t:ℝ)≤T := by
    rw [hcast]
    exact (Nat.floor_le (by positivity)).trans hquotup
  have hsqr := Real.sq_sqrt ht0.le
  have hsr : 4≤Real.sqrt T := Real.le_sqrt (by norm_num) ht0.le |>.mpr (by norm_num; exact hT)
  have hsr1 : 1≤Real.sqrt T := by linarith
  have huup : (u:ℝ)≤Real.sqrt T := Nat.floor_le (by positivity)
  have hulo : Real.sqrt T/2≤u := (Nat.div_two_lt_floor hsr1).le
  have hupos : (0:ℝ)<u := by linarith only [hulo,hsr]
  have hust : Real.sqrt T≤T/4 := by
    nlinarith only [hsqr, mul_nonneg (show 0≤Real.sqrt T from Real.sqrt_nonneg _)
      (show 0≤Real.sqrt T-4 by linarith)]
  exact ⟨by exact_mod_cast hz01,by exact_mod_cast hzle,by exact_mod_cast hzsq,
    by exact_mod_cast hupos,by exact_mod_cast huup.trans (hust.trans htlo),
    hzlo,hzup,htlo,htup,hulo,huup⟩

end BalancedPrimeMass
end

/- ActualWindow -/
section
open Filter Topology
namespace BalancedPrimeMass

noncomputable def middleScale (β : ℝ) (x : ℕ) : ℝ :=
  Real.exp ((Real.log (x:ℝ))^β)

theorem actual_middle_scale {β : ℝ} (hβ0 : 0<β) (hβ1 : β<1) :
    ∀ᶠ x : ℕ in atTop, 16≤middleScale β x ∧
      4*middleScale β x*middleScale β x ≤ (x:ℝ) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto (middleScale β) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hβ0).comp hlog)
  have he := (exp_sublinear_minus_linear hβ1 (show (0:ℝ)<1/2 by norm_num)).comp hlog
  have hhalf := (tendsto_order.1 he).2 (1/2) (by norm_num)
  filter_upwards [hT.eventually_ge_atTop 16,hhalf,eventually_gt_atTop (0:ℕ)] with x ht hx hx0
  refine ⟨ht, ?_⟩
  have hx1 : (0:ℝ)<x := by exact_mod_cast hx0
  let L := Real.log (x:ℝ)
  have hb : Real.exp (L^β-L/2) < 1/2 := by simpa only [Function.comp_def,div_eq_mul_inv,mul_comm,one_mul] using hx
  rw [Real.exp_sub] at hb
  have ha := (div_lt_iff₀ (Real.exp_pos (L/2))).mp hb
  have hs := mul_self_le_mul_self (show 0≤2*Real.exp (L^β) by positivity)
    (show 2*Real.exp (L^β)≤Real.exp (L/2) by linarith only [ha])
  change 4*Real.exp (L^β)*Real.exp (L^β) ≤ (x:ℝ)
  calc
    _ = (2*Real.exp (L^β))*(2*Real.exp (L^β)) := by ring
    _ ≤ Real.exp (L/2)*Real.exp (L/2) := hs
    _ = x := by rw [← Real.exp_add, show L/2+L/2=L by ring, Real.exp_log hx1]

end BalancedPrimeMass
end

/- ActualLogScales -/
section
open Filter Topology
namespace BalancedPrimeMass

noncomputable def cutoffZ (β : ℝ) (x : ℕ) : ℕ := ⌊(x:ℝ)/middleScale β x⌋₊
noncomputable def cutoffU (β : ℝ) (x : ℕ) : ℕ := ⌊Real.sqrt (middleScale β x)⌋₊

theorem log_gap_atTop {β : ℝ} (hβ : β<1) :
    Tendsto (fun L : ℝ => L-L^β) atTop atTop := by
  have he := (tendsto_order.1 (sublinear_log_ratio hβ)).2 (1/2) (by norm_num)
  apply tendsto_atTop_mono' _ _ (Tendsto.const_mul_atTop (r := (1/2:ℝ)) (by norm_num) tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ),he] with L hL hh
  have h := (div_lt_iff₀ hL).mp hh
  change (1/2:ℝ)*L ≤ L-L^β
  linarith only [h]

theorem cutoff_z_log_error {β : ℝ} (hβ : β<1) :
    Tendsto (fun x : ℕ => Real.log (cutoffZ β x:ℝ) -
      (Real.log (x:ℝ)-(Real.log (x:ℝ))^β)) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (floor_exp_log_error_limit (log_gap_atTop hβ)).comp hh
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx0
  have hx : (0:ℝ)<x := by exact_mod_cast hx0
  let L := Real.log (x:ℝ)
  change Real.log (⌊Real.exp (L-L^β)⌋₊:ℝ)-(L-L^β) =
    Real.log (⌊(x:ℝ)/Real.exp (L^β)⌋₊:ℝ)-(L-L^β)
  rw [Real.exp_sub, Real.exp_log hx]

theorem cutoff_u_log_error {β : ℝ} (hβ : 0<β) :
    Tendsto (fun x : ℕ => Real.log (cutoffU β x:ℝ) -
      (Real.log (x:ℝ))^β/2) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun L : ℝ => L^β/2) atTop atTop :=
    (tendsto_rpow_atTop hβ).atTop_div_const (by norm_num)
  simpa only [Function.comp_def,cutoffU,middleScale,Real.exp_half] using
    (floor_exp_log_error_limit h).comp hh

theorem cutoff_z_log_ratio {β : ℝ} (hβ : β<1) :
    Tendsto (fun x : ℕ => Real.log (cutoffZ β x:ℝ)/Real.log (x:ℝ)) atTop (𝓝 1) := by
  have hh : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (cutoff_z_log_error hβ).mul hh.inv_tendsto_atTop
  have hn := (sublinear_log_ratio hβ).comp hh
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub hn).add he
  rw [sub_zero,mul_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
  have hlog : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  change 1-(Real.log (x:ℝ))^β/Real.log (x:ℝ) +
    (Real.log (cutoffZ β x:ℝ)-(Real.log (x:ℝ)-(Real.log (x:ℝ))^β))*
    (Real.log (x:ℝ))⁻¹ = _
  field_simp
  <;> ring

end BalancedPrimeMass
end

/- WindowPNT -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem cutoff_z_atTop {β : ℝ} (hβ : β<1) :
    Tendsto (cutoffZ β) atTop atTop := by
  have hl : Tendsto (fun x:ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase := (log_gap_atTop hβ).comp hl
  have herr := (tendsto_order.1 (cutoff_z_log_error hβ)).1 (-1) (by norm_num)
  apply tendsto_atTop.2
  intro n
  filter_upwards [herr,hbase.eventually_ge_atTop (Real.log (n:ℝ)+1)] with x he hb
  by_contra! hnx
  have hn : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt hnx)
  have he' : -1 < Real.log (cutoffZ β x:ℝ) -
      (Real.log (x:ℝ)-(Real.log (x:ℝ))^β) := he
  have hb' : Real.log (n:ℝ)+1 ≤ Real.log (x:ℝ)-(Real.log (x:ℝ))^β := hb
  have h1 : Real.log (n:ℝ)<Real.log (cutoffZ β x:ℝ) := by linarith
  by_cases hz : cutoffZ β x = 0
  · rw [hz,Nat.cast_zero,Real.log_zero] at h1
    exact (not_lt_of_ge (Real.log_nonneg (by exact_mod_cast (Nat.zero_lt_of_lt hnx)))) h1
  · have hp : (0:ℝ)<cutoffZ β x := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact (not_le_of_gt ((Real.log_lt_log_iff hn hp).mp h1)) (by exact_mod_cast hnx.le)

noncomputable def πratio (n : ℕ) : ℝ :=
  (Nat.primeCounting n:ℝ)*Real.log (n:ℝ)/n

noncomputable def windowError (z x : ℕ) : ℝ :=
  ((Finset.Icc z x).image (fun n => |πratio n-1|) ∪ {0}).max'
    (by simp)

theorem windowError_nonneg (z x : ℕ) : 0≤windowError z x := by
  unfold windowError
  exact Finset.le_max' _ _ (by simp)

theorem windowError_ge {z x n : ℕ} (hz : z≤n) (hx : n≤x) :
    |πratio n-1|≤windowError z x := by
  unfold windowError
  apply Finset.le_max'
  apply Finset.mem_union_left
  exact Finset.mem_image_of_mem (fun n => |πratio n-1|) (Finset.mem_Icc.mpr ⟨hz,hx⟩)

theorem windowError_tendsto {z : ℕ → ℕ} (hz : Tendsto z atTop atTop)
    (pnt : Tendsto πratio atTop (𝓝 1)) :
    Tendsto (fun x => windowError (z x) x) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall (fun x => ha.trans_le (windowError_nonneg _ _))
  · intro a ha
    have he := (tendsto_order.1 (tendsto_iff_dist_tendsto_zero.mp pnt)).2 a ha
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    filter_upwards [hz.eventually_ge_atTop N] with x hx
    unfold windowError
    apply (Finset.max'_lt_iff _ _).2
    intro r hr
    rcases Finset.mem_union.mp hr with hr|hr
    · obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hr
      have h := hN n (hx.trans (Finset.mem_Icc.mp hn).1)
      simpa only [Real.dist_eq] using h
    · simpa only [Finset.mem_singleton.mp hr] using ha

theorem windowError_bounds {z x n : ℕ} (hz : 1<z) (hzn : z≤n) (hnx : n≤x) :
    (1-windowError z x)*(n:ℝ)/Real.log (n:ℝ) ≤ (Nat.primeCounting n:ℝ) ∧
    (Nat.primeCounting n:ℝ) ≤ (1+windowError z x)*(n:ℝ)/Real.log (n:ℝ) := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n from by omega)
  have hl := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hz.trans_le hzn)
  have ⟨h₁,h₂⟩ := abs_le.mp (windowError_ge hzn hnx)
  unfold πratio at h₁ h₂
  constructor
  · apply (div_le_iff₀ hl).2
    have h := (le_div_iff₀ hn).1 (show 1-windowError z x ≤ (Nat.primeCounting n:ℝ)*Real.log (n:ℝ)/n by linarith only [h₁])
    exact h
  · apply (le_div_iff₀ hl).2
    have h := (div_le_iff₀ hn).1 (show (Nat.primeCounting n:ℝ)*Real.log (n:ℝ)/n ≤ 1+windowError z x by linarith only [h₂])
    exact h

end BalancedPrimeMass
end

/- ClosingSqueeze -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem closing_q_squeeze {ι : Type*} {l : Filter ι}
    {Q a b w₁ w₂ w₃ : ι → ℝ}
    (ha : Tendsto a l (𝓝 1)) (hb : Tendsto b l (𝓝 1))
    (h₁ : Tendsto w₁ l (𝓝 0)) (h₂ : Tendsto w₂ l (𝓝 0))
    (h₃ : Tendsto w₃ l (𝓝 0))
    (h : ∀ᶠ x in l, b x*(1-w₁ x)-w₂ x ≤ Q x ∧ Q x≤a x+w₃ x) :
    Tendsto Q l (𝓝 1) := by
  have hlow := (hb.mul ((tendsto_const_nhds (x := (1:ℝ))).sub h₁)).sub h₂
  have hhigh := ha.add h₃
  simp only [sub_zero,mul_one,add_zero] at hlow hhigh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (h.mono (fun _ hx => hx.1)) (h.mono (fun _ hx => hx.2))

theorem closing_r_squeeze {ι : Type*} {l : Filter ι} {R E F : ι → ℝ}
    (hE : Tendsto E l (𝓝 0)) (hF : Tendsto F l (𝓝 0))
    (h : ∀ᶠ x in l, |R x-1|≤E x+F x) :
    Tendsto R l (𝓝 1) := by
  have hf := hE.add hF
  rw [add_zero] at hf
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hf)
  · exact Eventually.of_forall (fun _ => dist_nonneg)
  · exact h.mono (fun _ hx => by simpa only [Real.dist_eq] using hx)

end BalancedPrimeMass
end

/- CutoffRankin -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem cutoff_u_rankin_limit {α β : ℝ} (hα : 0<α) (hαβ : α<β) (hβ : β<1) :
    Tendsto (fun x : ℕ => (cutoffU β x:ℝ)^(-((Real.log (x:ℝ))^α)⁻¹))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE := cutoff_u_log_error (hα.trans hαβ)
  have hδ := ((tendsto_rpow_atTop hα).comp hlog).inv_tendsto_atTop
  have hSmall := (hδ.mul hE).neg
  have hSmall' := Real.continuous_exp.continuousAt.tendsto.comp hSmall
  have hMain := (stretched_decay_q hαβ hβ).2.comp hlog
  have hfin := hMain.mul hSmall'
  simp only [mul_zero,neg_zero,Real.exp_zero,zero_mul] at hfin
  refine hfin.congr' ?_
  filter_upwards [actual_middle_scale (hα.trans hαβ) hβ,eventually_gt_atTop (1:ℕ)] with x hx h1
  have hL : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast h1)
  let L := Real.log (x:ℝ)
  let u := (cutoffU β x:ℝ)
  have hu : 0<u := by
    change (0:ℝ) < (⌊Real.sqrt (middleScale β x)⌋₊:ℝ)
    exact_mod_cast (integer_cutoff_window hx.1 hx.2).2.2.2.1
  change Real.exp (-(1/2:ℝ)*L^(β-α)) *
    Real.exp (-((L^α)⁻¹ * (Real.log u-L^β/2))) = u^(-(L^α)⁻¹)
  rw [← Real.exp_add,Real.rpow_def_of_pos hu,Real.rpow_sub hL]
  congr 1
  ring

end BalancedPrimeMass
end

/- SmallCutoff -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem lower_over_middle_scale {α β : ℝ} (hβ : 0<β) (hαβ : α<β) :
    Tendsto (fun x : ℕ => middleScale α x/middleScale β x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (exp_sublinear_minus_linear (β := α/β) (c := 1)
    ((div_lt_iff₀ hβ).mpr (by simpa using hαβ)) (by norm_num)).comp
    ((tendsto_rpow_atTop hβ).comp hlog)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
  have hl : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  let L := Real.log (x:ℝ)
  change Real.exp ((L^β)^(α/β)-1*L^β) = Real.exp (L^α)/Real.exp (L^β)
  rw [← Real.rpow_mul hl.le,show β*(α/β)=α by field_simp,one_mul,Real.exp_sub]

theorem actual_low_cutoff {α β : ℝ} (hα : 0<α) (hαβ : α<β) (hβ : β<1) :
    ∀ᶠ x : ℕ in atTop, ⌊middleScale α x⌋₊ ≤ x/(cutoffZ β x+1) ∧
      ⌊middleScale α x⌋₊ ≤ cutoffZ β x := by
  have hratio := lower_over_middle_scale (hα.trans hαβ) hαβ
  have he := (tendsto_order.1 hratio).2 (1/4) (by norm_num)
  filter_upwards [he, actual_middle_scale (hα.trans hαβ) hβ] with x hx hw
  have hT : 0<middleScale β x := Real.exp_pos _
  have hsmall : middleScale α x ≤ middleScale β x/4 := by
    have hh := (div_lt_iff₀ hT).mp hx
    linarith
  obtain ⟨hz0,hzx,hxz,hu0,hu,hs,hs',ht,ht',hlow,hup⟩ := integer_cutoff_window hw.1 hw.2
  have hz : middleScale β x/4 ≤ (cutoffZ β x:ℝ) := by
    refine le_trans ?_ hs
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hw.2, hw.1]
  have hfloor : (⌊middleScale α x⌋₊:ℝ) ≤ middleScale α x :=
    Nat.floor_le (Real.exp_pos _).le
  exact ⟨by exact_mod_cast hfloor.trans (hsmall.trans ht),
    by exact_mod_cast hfloor.trans (hsmall.trans hz)⟩

end BalancedPrimeMass
end

/- ActualQ -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem middle_atTop {β : ℝ} (hβ : 0<β) :
    Tendsto (middleScale β) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop hβ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem actual_u_over_x {β : ℝ} (hβ : 0<β) (hβ1 : β<1) :
    Tendsto (fun x : ℕ => (cutoffU β x:ℝ)/x) atTop (𝓝 0) := by
  have hl : Tendsto (fun x:ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm := (exp_sublinear_minus_linear hβ1 (by norm_num : (0:ℝ)<1)).comp hl
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hm
  filter_upwards [actual_middle_scale hβ hβ1, eventually_gt_atTop (0:ℕ)] with x hx hxp
  obtain ⟨_,_,_,_,_,_,_,_,ht,_,_⟩ := integer_cutoff_window hx.1 hx.2
  have hux : (cutoffU β x:ℝ) ≤ middleScale β x := by
    exact (show (cutoffU β x:ℝ) ≤ (x/(cutoffZ β x+1):ℕ) by
      exact_mod_cast (integer_cutoff_window hx.1 hx.2).2.2.2.2.1).trans ht
  change (cutoffU β x:ℝ)/x ≤ Real.exp ((Real.log (x:ℝ))^β-1*Real.log (x:ℝ))
  rw [one_mul,Real.exp_sub,Real.exp_log (by exact_mod_cast hxp)]
  exact div_le_div_of_nonneg_right hux (by positivity)

theorem actual_u_over_middle {β : ℝ} (hβ : 0<β) (hβ1 : β<1) :
    Tendsto (fun x : ℕ => (cutoffU β x:ℝ)/middleScale β x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℕ => Real.sqrt (middleScale β x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (middle_atTop hβ)
  apply squeeze_zero' (Eventually.of_forall (fun x => div_nonneg (by positivity) (Real.exp_pos _).le)) _ ht.inv_tendsto_atTop
  filter_upwards [actual_middle_scale hβ hβ1] with x hx
  have hT : 0<middleScale β x := Real.exp_pos _
  have hh : 0<Real.sqrt (middleScale β x) := Real.sqrt_pos.2 hT
  have hs := (integer_cutoff_window hx.1 hx.2).2.2.2.2.2.2.2.2.2.2
  change (cutoffU β x:ℝ)/middleScale β x ≤ (Real.sqrt (middleScale β x))⁻¹
  calc
    _ ≤ Real.sqrt (middleScale β x)/middleScale β x := div_le_div_of_nonneg_right hs hT.le
    _ = _ := by
      apply (div_eq_iff hT.ne').2
      calc
        Real.sqrt (middleScale β x) = (Real.sqrt (middleScale β x))⁻¹ * (Real.sqrt (middleScale β x))^2 := by field_simp
        _ = _ := by rw [Real.sq_sqrt hT.le]

open scoped Classical in
noncomputable def qRatio (s : ℕ → Finset ℕ) (β : ℝ) (x : ℕ) : ℝ :=
  (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s x) (cutoffZ β x))).card:ℝ) *
    Real.log (x:ℝ) / ((x:ℝ)*tiltedProduct (s x) (-1))

theorem actual_q_limit_of_tilt_bound {α β M : ℝ} (hα : 0<α) (hαβ : α<β) (hβ : β<1)
    (s : ℕ → Finset ℕ)
    (hs : ∀ᶠ x in atTop, ∀ p∈s x, Nat.Prime p ∧ p≤⌊middleScale α x⌋₊)
    (pnt : Tendsto πratio atTop (𝓝 1))
    (hV : ∀ᶠ x in atTop, tiltedProduct (s x) (-1+((Real.log (x:ℝ))^α)⁻¹) /
      tiltedProduct (s x) (-1) ≤ M) :
    Tendsto (qRatio s β) atTop (𝓝 1) := by
  let z := cutoffZ β
  let u := cutoffU β
  let ε := fun x => windowError (z x) x
  let L := fun x : ℕ => Real.log (x:ℝ)
  let δ := fun x => (L x ^ α)⁻¹
  let U := fun x => tiltedProduct (s x) (-1)
  let V := fun x => tiltedProduct (s x) (-1+δ x) / U x
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hδ : Tendsto δ atTop (𝓝 0) := ((tendsto_rpow_atTop hα).comp hl).inv_tendsto_atTop
  have he : Tendsto ε atTop (𝓝 0) := windowError_tendsto (cutoff_z_atTop hβ) pnt
  have he1 := (tendsto_order.1 he).2 1 zero_lt_one
  have ha := ((tendsto_const_nhds (x := (1:ℝ))).add he).mul ((cutoff_z_log_ratio hβ).inv₀ one_ne_zero)
  simp only [add_zero,inv_one,mul_one] at ha
  have hb := ((tendsto_const_nhds (x := (1:ℝ))).sub he).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (actual_u_over_x (hα.trans hαβ) hβ))
  simp only [sub_zero,mul_one] at hb
  have hv0 : ∀ᶠ x in atTop, 0≤V x := by
    filter_upwards [hs, (tendsto_order.1 hδ).2 1 zero_lt_one] with x hx hd
    apply div_nonneg _ (product_pos_of_primes _ (fun p hp => (hx p hp).1)).le
    apply Finset.prod_nonneg
    intro p hp
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (hx p hp).1.one_lt) (by linarith only [hd])).le
  have h₁ : Tendsto (fun x => (u x:ℝ)^(-δ x)*V x) atTop (𝓝 0) := by
    have h := (cutoff_u_rankin_limit hα hαβ hβ).mul_const M
    rw [zero_mul] at h
    apply squeeze_zero' _ _ h
    · exact hv0.mono (fun _ hx => mul_nonneg (by positivity) hx)
    · exact hV.mono (fun _ hx => mul_le_mul_of_nonneg_left hx (by positivity))
  have h₃a : Tendsto (fun x : ℕ => L x * (x:ℝ)^(-δ x)) atTop (𝓝 0) := by
    have h := (rpow_mul_stretched_decay (c := 1) (d := 1-α) (b := 1)
      (by linarith : 0<1-α) zero_lt_one).comp hl
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
    have hx0 : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
    have hL : 0<L x := Real.log_pos (by exact_mod_cast hx)
    change L x ^ (1:ℝ) * Real.exp (-1*(L x)^(1-α)) = _
    rw [Real.rpow_one,neg_one_mul,Real.rpow_sub hL,Real.rpow_one,Real.rpow_def_of_pos hx0]
    congr 2
    change -(L x/L x^α) = L x * -((L x)^α)⁻¹
    ring
  have h₃ : Tendsto (fun x => L x*(x:ℝ)^(-δ x)*V x) atTop (𝓝 0) := by
    have h := h₃a.mul_const M
    rw [zero_mul] at h
    apply squeeze_zero' _ _ h
    · filter_upwards [hv0,eventually_gt_atTop (1:ℕ)] with x hx hxp
      exact mul_nonneg (mul_nonneg (Real.log_pos (by exact_mod_cast hxp)).le (by positivity)) hx
    · filter_upwards [hV,eventually_gt_atTop (1:ℕ)] with x hx hxp
      exact mul_le_mul_of_nonneg_left hx (mul_nonneg (Real.log_pos (by exact_mod_cast hxp)).le (by positivity))
  have h₂ : Tendsto (fun x => (Nat.primeCounting (z x):ℝ)*u x*L x/((x:ℝ)*U x)) atTop (𝓝 0) := by
    have h := ha.mul (actual_u_over_middle (hα.trans hαβ) hβ)
    rw [mul_zero] at h
    apply squeeze_zero' _ _ h
    · filter_upwards [hs,eventually_gt_atTop (1:ℕ)] with x hS hx
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_pos (by exact_mod_cast hx)).le)
        (mul_nonneg (by positivity) (product_pos_of_primes _ (fun p hp => (hS p hp).1)).le)
    · filter_upwards [hs,actual_middle_scale (hα.trans hαβ) hβ] with x hS hx
      obtain ⟨hz,hzx,_,_,_,_,hzT,_,_,_,_⟩ := integer_cutoff_window hx.1 hx.2
      have hX : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
      have hL : 0<L x := Real.log_pos (by exact_mod_cast hz.trans_le hzx)
      have hZ : 0<Real.log (z x:ℝ) := Real.log_pos (by exact_mod_cast hz)
      have hU : 1≤U x := product_one_le _ (fun p hp => (hS p hp).1)
      have hU0 : 0<U x := lt_of_lt_of_le zero_lt_one hU
      have hT : 0<middleScale β x := Real.exp_pos _
      have hp := (windowError_bounds hz (le_refl (z x)) hzx).2
      have hh : (Nat.primeCounting (z x):ℝ) ≤ (1+ε x)*((x:ℝ)/middleScale β x)/Real.log (z x:ℝ) :=
        hp.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzT
          (add_nonneg zero_le_one (windowError_nonneg _ _))) hZ.le)
      calc
        _ ≤ (Nat.primeCounting (z x):ℝ)*u x*L x/x :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) hL.le) hX
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hU hX.le)
        _ ≤ ((1+ε x)*((x:ℝ)/middleScale β x)/Real.log (z x:ℝ))*u x*L x/x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hh (by positivity)) hL.le) hX.le
        _ = _ := by
          change _ = (1+ε x)*(Real.log (z x:ℝ)/L x)⁻¹*((u x:ℝ)/middleScale β x)
          rw [inv_div]
          field_simp
          <;> ring
  apply closing_q_squeeze ha hb h₁ h₂ h₃
  filter_upwards [hs,actual_middle_scale (hα.trans hαβ) hβ,actual_low_cutoff hα hαβ hβ,
    he1,(tendsto_order.1 hδ).2 1 zero_lt_one] with x hS hx hlw hε hδx
  obtain ⟨hz,hzx,hxz,hu0,hu,_,_,_,_,_,_⟩ := integer_cutoff_window hx.1 hx.2
  have hn : 0<L x := Real.log_pos (by exact_mod_cast hz.trans_le hzx)
  have hh := q_normalized (s x) hz hzx hxz hu hu0
    (fun p hp => ⟨(hS p hp).1,(hS p hp).2.trans hlw.2⟩)
    (windowError_nonneg (z x) x) hε.le
    (inv_nonneg.mpr (Real.rpow_nonneg hn.le _)) hδx
    (fun _ hzn hnx => windowError_bounds hz hzn hnx)
  simp only [inv_div]
  exact hh

end BalancedPrimeMass
end

/- TiltFromMertens -/
section
open Filter Topology
open scoped BigOperators
namespace BalancedPrimeMass

def PrimeLogMoment : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, (∑ p∈Nat.primesLE n, Real.log (p:ℝ)/p) ≤ C*Real.log n

/-- Actual moving small-prime sieve asymptotic, from PNT and a Mertens log-moment bound. -/
theorem actual_q_limit {α β : ℝ} (hα : 0<α) (hαβ : α<β) (hβ : β<1)
    (s : ℕ → Finset ℕ)
    (hs : ∀ᶠ x in atTop, ∀ p∈s x, Nat.Prime p ∧ p≤⌊middleScale α x⌋₊)
    (pnt : Tendsto πratio atTop (𝓝 1)) (mertens : PrimeLogMoment) :
    Tendsto (qRatio s β) atTop (𝓝 1) := by
  obtain ⟨C,hC,hCtail⟩ := mertens
  let y := fun x => ⌊middleScale α x⌋₊
  have hy : Tendsto y atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [(middle_atTop hα).eventually_ge_atTop (n:ℝ)] with x hx
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hx
  let L := fun x : ℕ => Real.log (x:ℝ)
  let δ := fun x => (L x ^ α)⁻¹
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hδ : Tendsto δ atTop (𝓝 0) := ((tendsto_rpow_atTop hα).comp hl).inv_tendsto_atTop
  refine actual_q_limit_of_tilt_bound hα hαβ hβ s hs pnt (M := Real.exp
    (Real.exp 1/(1-(2:ℝ)^(-(1/2:ℝ)))*C)) ?_
  filter_upwards [hy.eventually hCtail, hy.eventually_ge_atTop 1,
    (tendsto_order.1 hδ).2 (1/2) (by norm_num),
    hs,eventually_gt_atTop (1:ℕ)] with x hm hy1 hsmall hS hx
  have hL : 0<L x := Real.log_pos (by exact_mod_cast hx)
  have hpw : 0<L x^α := Real.rpow_pos_of_pos hL _
  have hδ0 : 0≤δ x := inv_nonneg.mpr hpw.le
  have hlogy : Real.log (y x:ℝ) ≤ L x^α := by
    have h := Real.log_le_log (show (0:ℝ)<y x by exact_mod_cast (show 0<y x by omega))
      (Nat.floor_le (Real.exp_pos _).le)
    simpa only [middleScale,Real.log_exp,L] using h
  have hsub : s x ⊆ Nat.primesLE (y x) := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(hS p hp).2,(hS p hp).1⟩
  have hmass : (∑ p∈s x, Real.log (p:ℝ)/p) ≤ C*(L x^α) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans
      (hm.trans (mul_le_mul_of_nonneg_left hlogy hC))
    intro p hp _
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)) (by positivity)
  apply tilt_ratio_le_of_logmoment (s x) hδ0 hsmall.le (fun p hp => (hS p hp).1)
  · intro p hp
    have h := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast (hS p hp).1.pos)
      (show (p:ℝ)≤y x by exact_mod_cast (hS p hp).2)
    calc
      _ ≤ δ x*(L x^α) := mul_le_mul_of_nonneg_left (h.trans hlogy) hδ0
      _ = 1 := inv_mul_cancel₀ hpw.ne'
  · calc
      _ ≤ δ x*(C*(L x^α)) := mul_le_mul_of_nonneg_left hmass hδ0
      _ = C := by dsimp only [δ]; field_simp

end BalancedPrimeMass
end

/- ActualR -/
section
open Filter Topology
open scoped BigOperators
namespace BalancedPrimeMass

def PrimeProductBound : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, tiltedProduct (Nat.primesLE n) (-1) ≤ C*Real.log n

def PrimeReciprocalBound : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop,
    (∑ p∈Nat.primesLE n, (1:ℝ)/p) ≤ C*Real.log (Real.log n)

theorem product_mono_primes {s t : Finset ℕ} (hst : s⊆t) (ht : ∀ p∈t, Nat.Prime p) :
    tiltedProduct s (-1) ≤ tiltedProduct t (-1) := by
  simp only [tiltedProduct,Real.rpow_neg_one]
  apply Finset.prod_le_prod_of_subset_of_one_le hst
  · intro p hp
    exact inv_nonneg.mpr (euler_factor_pos (ht p (hst hp))).le
  ·
    intro p hp _
    exact one_le_inv₀ (euler_factor_pos (ht p hp)) |>.2 (by simp)

open scoped Classical in
noncomputable def rRatio (s : ℕ → Finset ℕ) (β : ℝ) (x : ℕ) : ℝ :=
  (((Finset.Icc 1 x).filter (Supported (fun p => p≤cutoffZ β x ∧ p∉s x))).card:ℝ) *
    tiltedProduct (s x) (-1)/(x:ℝ)

theorem actual_r_limit {α β η : ℝ} (hα : 0<α) (hαβ : α<β) (hβ : β<1)
    (hη : 0<η) (hαη : α+η<1)
    (s : ℕ → Finset ℕ)
    (hs : ∀ᶠ x in atTop, ∀ p∈s x, Nat.Prime p ∧ p≤⌊middleScale α x⌋₊)
    (pnt : Tendsto πratio atTop (𝓝 1))
    (mP : PrimeProductBound) (mH : PrimeReciprocalBound) :
    Tendsto (rRatio s β) atTop (𝓝 1) := by
  obtain ⟨C,hC,hP⟩ := mP
  obtain ⟨K,hK,hH⟩ := mH
  let z := cutoffZ β
  let t := fun x => x/(z x+1)
  let ε := fun x => windowError (z x) x
  let y := fun x => ⌊middleScale α x⌋₊
  let L := fun x : ℕ => Real.log (x:ℝ)
  let k := fun x => ⌊L x^η⌋₊
  let U := fun x => tiltedProduct (s x) (-1)
  let H := fun x => ∑ p∈s x, (1:ℝ)/p
  let B := fun x => ∑ j∈Finset.range (k x+1), ((s x).card.choose j:ℝ)
  let F := fun x => H x^(k x+1)/((k x+1).factorial:ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto y atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [(middle_atTop hα).eventually_ge_atTop (n:ℝ)] with x hx
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hx
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [actual_middle_scale (hα.trans hαβ) hβ,
      (middle_atTop (hα.trans hαβ)).eventually_ge_atTop (4*(n:ℝ))] with x hx hg
    exact_mod_cast (show (n:ℝ) ≤ (t x:ℝ) from (by linarith only [hg] : (n:ℝ)≤middleScale β x/4).trans
      (integer_cutoff_window hx.1 hx.2).2.2.2.2.2.2.2.1)
  have hylog : ∀ᶠ x in atTop, Real.log (y x:ℝ) ≤ L x^α := by
    filter_upwards [hy.eventually_ge_atTop 1] with x hx
    have hh := Real.log_le_log (show (0:ℝ)<y x by exact_mod_cast (show 0<y x by omega))
      (Nat.floor_le (Real.exp_pos _).le)
    simpa only [y,middleScale,L,Real.log_exp] using hh
  have hsub : ∀ᶠ x in atTop, s x ⊆ Nat.primesLE (y x) := hs.mono (fun x hx p hp =>
    Nat.mem_primesLE.mpr ⟨(hx p hp).2,(hx p hp).1⟩)
  have hU : ∀ᶠ x in atTop, 0≤U x ∧ U x≤C*(L x)^α := by
    filter_upwards [hsub,hy.eventually hP,hylog,hs] with x hx hp hl hS
    exact ⟨(product_pos_of_primes _ (fun p hp => (hS p hp).1)).le,
      (product_mono_primes hx (fun p hp => (Nat.mem_primesLE.mp hp).2)).trans
        (hp.trans (mul_le_mul_of_nonneg_left hl hC))⟩
  have hH' : ∀ᶠ x in atTop, H x≤K*Real.log (L x) := by
    filter_upwards [hsub,hy.eventually hH,hylog,hy.eventually_ge_atTop 2,hL.eventually_ge_atTop 1] with x hx hh hl hy2 hLx
    have hb : H x ≤ K*Real.log (Real.log (y x:ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => by positivity)).trans hh
    have hlog : Real.log (Real.log (y x:ℝ)) ≤ Real.log (L x^α) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1<y x by omega))) hl
    rw [Real.log_rpow (by linarith : 0<L x)] at hlog
    refine hb.trans (mul_le_mul_of_nonneg_left (hlog.trans ?_) hK)
    have hpos := Real.log_nonneg hLx
    nlinarith only [hpos,hαβ,hβ]
  have hB0 : Tendsto (fun x : ℕ => B x*(L x)^α/x) atTop (𝓝 0) := by
    have hd := ((polynomial_sublinear_exponential (d := η+α) hαη (by norm_num : (0:ℝ)<1)).const_mul 2).comp hL
    simp only [mul_zero] at hd
    apply squeeze_zero' _ _ hd
    · exact Eventually.of_forall (fun _ => by dsimp [B]; positivity)
    · filter_upwards [hL.eventually_ge_atTop 1,hs,eventually_gt_atTop (0:ℕ)] with x hl hS hx
      have hn : ((s x).card:ℝ)≤Real.exp (L x^α) := by
        have hc : (s x).card≤y x := by
          have hb : s x ⊆ Finset.Icc 1 (y x) := fun p hp =>
            Finset.mem_Icc.mpr ⟨(hS p hp).1.one_le,(hS p hp).2⟩
          simpa using Finset.card_le_card hb
        exact (by exact_mod_cast hc : ((s x).card:ℝ)≤(y x:ℝ)).trans (Nat.floor_le (Real.exp_pos _).le)
      have he := coefficient_cutoff_bound (s x).card hl hη.le hn
      have hXp : (0:ℝ)<x := by exact_mod_cast hx
      change B x*(L x)^α/x ≤ 2*((L x)^(η+α)*Real.exp ((L x)^(α+η)-1*L x))
      rw [one_mul,Real.exp_sub,show Real.exp (L x) = x from Real.exp_log hXp,Real.rpow_add (by linarith : 0<L x)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hXp.le).trans_eq (by ring)
  have hF0 : Tendsto (fun x : ℕ => F x*(L x)^α) atTop (𝓝 0) := by
    have hr := (log_harmonic_factorial_tail (d := α) hη hK (fun q => K*Real.log q) (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
      exact ⟨mul_nonneg hK (Real.log_nonneg hq),le_rfl⟩)).comp hL
    apply squeeze_zero' _ _ hr
    · exact Eventually.of_forall (fun _ => by dsimp [F,H]; positivity)
    · filter_upwards [hH'] with x hx
      have h1 : 0≤H x := by dsimp [H]; positivity
      have hm := pow_le_pow_left₀ h1 hx (k x+1)
      change F x * (L x)^α ≤ (L x)^α * (K*Real.log (L x))^(k x+1)/((k x+1).factorial:ℝ)
      rw [mul_comm (F x),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (by positivity)) (by positivity)
  have hE : Tendsto (fun x => (B x+2*(x:ℝ)*F x)*U x/x) atTop (𝓝 0) := by
    have h := (hB0.add (hF0.const_mul 2)).const_mul C
    simp only [mul_zero,add_zero] at h
    apply squeeze_zero' _ _ h
    · filter_upwards [hU] with x hx
      exact div_nonneg (mul_nonneg (by dsimp [B,F,H]; positivity) hx.1) (by positivity)
    · filter_upwards [hU,eventually_gt_atTop (0:ℕ)] with x hu hx
      have hp : (0:ℝ)<x := by exact_mod_cast hx
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (by dsimp [B,F,H]; positivity)) hp.le).trans_eq ?_
      field_simp
      <;> ring
  have he : Tendsto ε atTop (𝓝 0) := windowError_tendsto (cutoff_z_atTop hβ) pnt
  have hd : Tendsto (fun x => (L x)^β / Real.log (z x:ℝ)) atTop (𝓝 0) := by
    have h := ((sublinear_log_ratio hβ).comp hL).div (cutoff_z_log_ratio hβ) one_ne_zero
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ), actual_middle_scale (hα.trans hαβ) hβ] with x hx hw
    have hzl : 0<Real.log (z x:ℝ) := Real.log_pos (by exact_mod_cast (integer_cutoff_window hw.1 hw.2).1)
    have hxl : 0<L x := Real.log_pos (by exact_mod_cast hx)
    change (L x)^β / L x / (Real.log (z x:ℝ)/L x) = _
    field_simp
  have hC0 : Tendsto (fun x => (1+ε x)/Real.log (z x:ℝ)*tiltedProduct (Nat.primesLE (t x)) (-1)) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1:ℝ))).add he).mul hd).const_mul C
    simp only [add_zero,mul_zero] at h
    apply squeeze_zero' _ _ h
    · filter_upwards [actual_middle_scale (hα.trans hαβ) hβ] with x hx
      have hl : 0<Real.log (z x:ℝ) := Real.log_pos (by exact_mod_cast (integer_cutoff_window hx.1 hx.2).1)
      exact mul_nonneg (div_nonneg (add_nonneg zero_le_one (windowError_nonneg _ _)) hl.le)
        (product_pos_of_primes _ (fun p hp => (Nat.mem_primesLE.mp hp).2)).le
    · filter_upwards [ht.eventually hP,ht.eventually_ge_atTop 1,actual_middle_scale (hα.trans hαβ) hβ] with x hpt ht1 hx
      have hl : 0<Real.log (z x:ℝ) := Real.log_pos (by exact_mod_cast (integer_cutoff_window hx.1 hx.2).1)
      have htup := (integer_cutoff_window hx.1 hx.2).2.2.2.2.2.2.2.2.1
      have hlogt : Real.log (t x:ℝ) ≤ L x^β := by
        have hh := Real.log_le_log (show (0:ℝ)<t x by exact_mod_cast (show 0<t x by omega)) htup
        simpa only [middleScale,Real.log_exp,L] using hh
      refine (mul_le_mul_of_nonneg_left (hpt.trans (mul_le_mul_of_nonneg_left hlogt hC))
        (div_nonneg (add_nonneg zero_le_one (windowError_nonneg _ _)) hl.le)).trans_eq ?_
      ring
  apply closing_r_squeeze hE hC0
  filter_upwards [hs,actual_middle_scale (hα.trans hαβ) hβ,actual_low_cutoff hα hαβ hβ,
    (tendsto_order.1 he).2 1 zero_lt_one] with x hS hx hl hε
  obtain ⟨hz,hzx,hxz,_,_,_,_,_,_,_,_⟩ := integer_cutoff_window hx.1 hx.2
  exact r_normalized (s x) hz hzx hxz (fun p hp => ⟨(hS p hp).1,(hS p hp).2.trans hl.2⟩)
    (k x) (fun p hp => (hS p hp).2.trans hl.1)
    (windowError_nonneg (z x) x) hε.le (fun _ hzn hnx => windowError_bounds hz hzn hnx)

end BalancedPrimeMass
end

/- ProductEndpoint -/
section
open Filter Topology
namespace BalancedPrimeMass

open scoped Classical in
noncomputable def qrProductRatio (s : ℕ → Finset ℕ) (β : ℝ) (x : ℕ) : ℝ :=
  ((((Finset.Icc 1 x).filter (Mixed (fun p => p∈s x) (cutoffZ β x))).card:ℝ) *
   (((Finset.Icc 1 x).filter (Supported (fun p => p≤cutoffZ β x ∧ p∉s x))).card:ℝ)) *
    Real.log (x:ℝ)/(x:ℝ)^2

theorem actual_product_limit {α β : ℝ} (hα : 0<α) (hαβ : α<β) (hβ : β<1)
    (s : ℕ → Finset ℕ)
    (hs : ∀ᶠ x in atTop, ∀ p∈s x, Nat.Prime p ∧ p≤⌊middleScale α x⌋₊)
    (pnt : Tendsto πratio atTop (𝓝 1)) (mL : PrimeLogMoment)
    (mP : PrimeProductBound) (mH : PrimeReciprocalBound) :
    Tendsto (qrProductRatio s β) atTop (𝓝 1) := by
  have hη : 0<(1-α)/2 := by linarith
  have hαη : α+(1-α)/2<1 := by linarith
  have ha := actual_q_limit hα hαβ hβ s hs pnt mL
  have hb := actual_r_limit hα hαβ hβ hη hαη s hs pnt mP mH
  have h := ha.mul hb
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with x hS hx
  have hU := (product_pos_of_primes (s x) (fun p hp => (hS p hp).1)).ne'
  have hX : (x:ℝ)≠0 := by exact_mod_cast hx.ne'
  simp only [qRatio,rRatio,qrProductRatio]
  field_simp
  <;> ring

end BalancedPrimeMass
end

/- HarmonicLimits -/
section
open Filter Topology
open scoped BigOperators
namespace BalancedPrimeMass

noncomputable def lowCutoff (α : ℝ) (x : ℕ) : ℕ := ⌊middleScale α x⌋₊
noncomputable def loglog (x : ℕ) : ℝ := Real.log (Real.log (x:ℝ))
noncomputable def harmonicPrimes (n : ℕ) : ℝ := ∑ p∈Nat.primesLE n, (1:ℝ)/p

def PrimeHarmonicMertens : Prop :=
  ∃ c : ℝ, Tendsto (fun n => harmonicPrimes n-loglog n) atTop (𝓝 c)

theorem loglog_atTop : Tendsto loglog atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem lowCutoff_atTop {α : ℝ} (hα : 0<α) : Tendsto (lowCutoff α) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(middle_atTop hα).eventually_ge_atTop (n:ℝ)] with x hx
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hx

theorem low_log_ratio {α : ℝ} (hα : 0<α) :
    Tendsto (fun x : ℕ => Real.log (lowCutoff α x:ℝ) / (Real.log (x:ℝ))^α) atTop (𝓝 1) := by
  have hL : Tendsto (fun x:ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hP := tendsto_rpow_atTop hα
  have hf := ((floor_exp_log_error_limit hP).comp hL).mul ((hP.comp hL).inv_tendsto_atTop)
  have h := (tendsto_const_nhds (x := (1:ℝ))).add hf
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
  have hp : 0<(Real.log (x:ℝ))^α := Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hx)) _
  change 1+(Real.log (lowCutoff α x:ℝ)-(Real.log (x:ℝ))^α)*((Real.log (x:ℝ))^α)⁻¹ = _
  field_simp <;> ring

/-- Log ratios of the cutoffs imply the corresponding double-log ratios. -/
theorem double_log_ratio {f : ℕ → ℕ} {a : ℝ} (hf : Tendsto f atTop atTop)
    (h : Tendsto (fun x : ℕ => Real.log (f x:ℝ)/(Real.log (x:ℝ))^a) atTop (𝓝 1)) :
    Tendsto (fun x : ℕ => loglog (f x)/loglog x) atTop (𝓝 a) := by
  have hh := (Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp h
  rw [Real.log_one] at hh
  have ht := (tendsto_const_nhds (x := a)).add (hh.mul loglog_atTop.inv_tendsto_atTop)
  rw [mul_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 1,eventually_gt_atTop (1:ℕ),loglog_atTop.eventually_gt_atTop 0] with x hx hX hhx
  have hfpos : 0<Real.log (f x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hpos : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hp : 0<(Real.log (x:ℝ))^a := Real.rpow_pos_of_pos hpos _
  change a+Real.log (Real.log (f x:ℝ)/(Real.log (x:ℝ))^a)*(loglog x)⁻¹ = _
  rw [Real.log_div hfpos.ne' hp.ne',Real.log_rpow hpos]
  change a+(loglog (f x)-a*loglog x)*(loglog x)⁻¹ = _
  field_simp <;> ring

theorem harmonic_cutoff_ratio {f : ℕ → ℕ} {a : ℝ} (hf : Tendsto f atTop atTop)
    (h : Tendsto (fun x : ℕ => Real.log (f x:ℝ)/(Real.log (x:ℝ))^a) atTop (𝓝 1))
    (m : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => harmonicPrimes (f x)/loglog x) atTop (𝓝 a) := by
  obtain ⟨c,hc⟩ := m
  have h₁ := (hc.comp hf).mul loglog_atTop.inv_tendsto_atTop
  have ht := (double_log_ratio hf h).add h₁
  simp only [mul_zero,add_zero] at ht
  refine ht.congr' (Eventually.of_forall (fun x => ?_))
  change loglog (f x)/loglog x + (harmonicPrimes (f x)-loglog (f x))*(loglog x)⁻¹ = _
  ring

theorem harmonic_moving_limits {α β : ℝ} (hα : 0<α) (hβ : β<1) (m : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => (harmonicPrimes (lowCutoff α x)+harmonicPrimes x-
      harmonicPrimes (cutoffZ β x))/loglog x) atTop (𝓝 α) ∧
    Tendsto (fun x : ℕ => (harmonicPrimes (cutoffZ β x)-harmonicPrimes (lowCutoff α x))/loglog x)
      atTop (𝓝 (1-α)) := by
  have hy := harmonic_cutoff_ratio (lowCutoff_atTop hα) (low_log_ratio hα) m
  have hz := harmonic_cutoff_ratio (a := 1) (cutoff_z_atTop hβ)
    (by simpa only [Real.rpow_one] using cutoff_z_log_ratio hβ) m
  have hx := harmonic_cutoff_ratio (f := id) (a := 1) tendsto_id (by
    simp only [id_eq,Real.rpow_one]
    refine (tendsto_const_nhds (x := (1:ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
    exact (div_self (Real.log_pos (by exact_mod_cast hx)).ne').symm) m
  constructor
  · have out := (hy.add hx).sub hz
    rw [add_sub_cancel_right] at out
    simpa only [id_eq,add_div,sub_div] using out
  · simpa only [sub_div] using hz.sub hy

end BalancedPrimeMass
end

/- Partition -/
section
open scoped BigOperators
namespace BalancedPrimeMass

def window (q : Nat → Prop) (old y z p : Nat) : Prop :=
  if p ≤ old then q p else p ≤ y ∨ z < p

/-- Stage j+1 preserves the prefix through x j. -/
def stage (x y z : Nat → Nat) : Nat → Nat → Prop
  | 0 => fun p=>p≤y 0 ∨ z 0<p
  | j+1 => window (stage x y z j) (x j) (y (j+1)) (z (j+1))

theorem stages_agree (x y z : Nat→Nat) (hx : Monotone x)
    {j k p : Nat} (hjk : j≤k) (hp : p≤x j) :
    stage x y z k p ↔ stage x y z j p := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    change (if p≤x k then stage x y z k p else _) ↔ _
    rw [if_pos (hp.trans (hx hjk))]
    exact ih

noncomputable def fixedPartition (x y z : Nat→Nat)
    (hex : ∀ p, ∃ j,p≤x j) (p : Nat) : Prop :=
  stage x y z (Nat.find (hex p)) p

theorem fixedPartition_agrees (x y z : Nat→Nat) (hx : Monotone x)
    (hex : ∀ p,∃ j,p≤x j) {j p : Nat} (hp : p≤x j) :
    fixedPartition x y z hex p ↔ stage x y z j p := by
  have hle : Nat.find (hex p)≤j := Nat.find_min' (hex p) hp
  exact (stages_agree x y z hx hle (Nat.find_spec (hex p))).symm

theorem current_middle_band (x y z : Nat→Nat) (hx : Monotone x)
    (hex : ∀ p,∃ j,p≤x j) {j p : Nat}
    (hy : x j≤y (j+1)) (hp : p≤x (j+1)) (hp₁ : y (j+1)<p) (hp₂ : p≤z (j+1)) :
    ¬ fixedPartition x y z hex p := by
  rw [fixedPartition_agrees x y z hx hex hp]
  change ¬ (if p≤x j then stage x y z j p else _)
  rw [if_neg (not_le_of_gt (hy.trans_lt hp₁))]
  exact not_or.mpr ⟨not_le_of_gt hp₁,not_lt_of_ge hp₂⟩

theorem current_outer_bands (x y z : Nat→Nat) (hx : Monotone x)
    (hex : ∀ p,∃ j,p≤x j) {j p : Nat}
    (hp : p≤x (j+1)) (hnew : x j<p) (h : p≤y (j+1) ∨ z (j+1)<p) :
    fixedPartition x y z hex p := by
  rw [fixedPartition_agrees x y z hx hex hp]
  change if p≤x j then stage x y z j p else _
  simpa [if_neg (not_le_of_gt hnew)] using h


noncomputable def assigned (q : Prop) (w : ℝ) : ℝ := @ite ℝ q (Classical.propDecidable q) w 0

noncomputable def weightOn (s : Finset Nat) (q : Nat → Prop) (w : Nat → ℝ) : ℝ := by
  classical
  exact ∑ p∈s, assigned (q p) (w p)

theorem fixed_weight_discrepancy (x y z : Nat→Nat) (hx : Monotone x)
    (hex : ∀ p,∃ j,p≤x j) (j : Nat) (hy : x j≤y (j+1)) (hyz : y (j+1)≤z (j+1))
    (s : Finset Nat) (hs : ∀ p∈s,p≤x (j+1)) (w : Nat→ℝ) (hw : ∀ p,0≤w p) :
    0≤weightOn s (fun p=>p≤y (j+1) ∨ z (j+1)<p) w-weightOn s (fixedPartition x y z hex) w ∧
    weightOn s (fun p=>p≤y (j+1) ∨ z (j+1)<p) w-weightOn s (fixedPartition x y z hex) w
      ≤ weightOn s (fun p=>p≤x j) w := by
  classical
  simp only [weightOn, ←Finset.sum_sub_distrib]
  have P (p : Nat) (hp : p∈s) :
      let D := assigned (p≤y (j+1) ∨ z (j+1)<p) (w p) -
        assigned (fixedPartition x y z hex p) (w p)
      0≤D ∧ D ≤ assigned (p≤x j) (w p) := by
    dsimp
    by_cases hprev : p≤x j
    · have houter : p≤y (j+1) ∨ z (j+1)<p := Or.inl (hprev.trans hy)
      by_cases hh : fixedPartition x y z hex p <;> simp [assigned,hprev,houter,hh,hw]
    · by_cases houter : p≤y (j+1) ∨ z (j+1)<p
      · have hh := current_outer_bands x y z hx hex (hs p hp) (lt_of_not_ge hprev) houter
        simp [assigned,hprev,houter,hh]
      · have hz : p≤z (j+1) := le_of_not_gt (fun h=>houter (Or.inr h))
        have hy' : y (j+1)<p := lt_of_not_ge (fun h=>houter (Or.inl h))
        have hh := current_middle_band x y z hx hex hy (hs p hp) hy' hz
        simp [assigned,hprev,houter,hh]
  exact ⟨Finset.sum_nonneg (fun p hp=>(P p hp).1),
     Finset.sum_le_sum (fun p hp=>(P p hp).2)⟩
end BalancedPrimeMass
end

/- FixedConstruction -/
section
open Filter Topology
namespace BalancedPrimeMass

theorem rapidlyGrowingCutoffs {α : ℝ} (hα : 0<α) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ Tendsto x atTop atTop ∧
      (∀ j, x j < lowCutoff α (x (j+1))) ∧
      (∀ j, 0<loglog (x j)) ∧
      (∀ j : ℕ, ((j:ℝ)+1)*loglog (x j) ≤ loglog (x (j+1))) := by
  obtain ⟨a,ha⟩ := (loglog_atTop.eventually_gt_atTop 0).exists
  have nex (j n : ℕ) : ∃ m, n<m ∧ n<lowCutoff α m ∧
      0<loglog m ∧ ((j:ℝ)+1)*loglog n≤loglog m := by
    apply Eventually.exists (f := atTop)
    filter_upwards [eventually_gt_atTop n,(lowCutoff_atTop hα).eventually_gt_atTop n,
      loglog_atTop.eventually_gt_atTop 0,loglog_atTop.eventually_ge_atTop (((j:ℝ)+1)*loglog n)]
    with m h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  let x : ℕ → ℕ := fun j => Nat.rec a (fun i n => Classical.choose (nex i n)) j
  have st (j : ℕ) : x j < x (j+1) ∧ x j < lowCutoff α (x (j+1)) ∧
      0<loglog (x (j+1)) ∧ ((j:ℝ)+1)*loglog (x j)≤loglog (x (j+1)) :=
    Classical.choose_spec (nex j (x j))
  have hmono : StrictMono x := strictMono_nat_of_lt_succ (fun j => (st j).1)
  refine ⟨x,hmono,hmono.tendsto_atTop,fun j => (st j).2.1,?_,fun j => (st j).2.2.2⟩
  intro j
  cases j with
  | zero => exact ha
  | succ j => exact (st j).2.2.1

open scoped Classical in
noncomputable def countSupported (f : ℕ → Prop) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (Supported f)).card

theorem constrained_counts_congr (x : ℕ) (f g : ℕ → Prop)
    (h : ∀ p, Nat.Prime p → p≤x → (f p ↔ g p)) :
    countSupported f x = countSupported g x := by
  classical
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro n hn
  have hX := Finset.mem_Icc.mp hn
  exact forall_congr' (fun p => forall_congr' (fun hp => forall_congr' (fun hd =>
    h p hp ((Nat.le_of_dvd (by omega) hd).trans hX.2))))

open scoped Classical in
noncomputable def selectedPrimes (f : ℕ → Prop) (y : ℕ) : Finset ℕ :=
  (Nat.primesLE y).filter f

@[simp] theorem selectedPrimes_iff {f : ℕ → Prop} {y p : ℕ} :
    p∈selectedPrimes f y ↔ p≤y ∧ Nat.Prime p ∧ f p := by
  simp only [selectedPrimes, Finset.mem_filter, Nat.mem_primesLE, and_assoc]

theorem stage_colors {x y z : ℕ → ℕ} (hx : Monotone x)
    (hex : ∀ p, ∃ j,p≤x j) {j p : ℕ}
    (hy : x j≤y (j+1)) (hyz : y (j+1)≤z (j+1)) (hp : p≤x (j+1)) :
    fixedPartition x y z hex p ↔
      p≤y (j+1) ∧ fixedPartition x y z hex p ∨ z (j+1)<p := by
  by_cases hz : z (j+1)<p
  · exact iff_of_true (current_outer_bands x y z hx hex hp (by omega) (Or.inr hz)) (Or.inr hz)
  · by_cases hle : p≤y (j+1)
    · simp only [hle,true_and,hz,or_false]
    · have hn := current_middle_band x y z hx hex hy hp (lt_of_not_ge hle) (le_of_not_gt hz)
      simp only [hle,false_and,hz,or_false,hn]

end BalancedPrimeMass
end

/- HarmonicWeights -/
section
open Filter Topology
open scoped BigOperators
namespace BalancedPrimeMass

noncomputable def chosenHarmonic (f : ℕ → Prop) (x : ℕ) : ℝ :=
  weightOn (Nat.primesLE x) f (fun p => (1:ℝ)/p)

theorem harmonic_prefix {x y : ℕ} (h : y≤x) :
    chosenHarmonic (fun p => p≤y) x = harmonicPrimes y := by
  classical
  simp only [chosenHarmonic,weightOn,assigned,harmonicPrimes]
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter,Nat.mem_primesLE]
  exact ⟨fun hp => ⟨hp.2,hp.1.2⟩, fun hp => ⟨⟨hp.1.trans h,hp.2⟩,hp.1⟩⟩

theorem harmonic_outer {x y z : ℕ} (hyz : y≤z) (hzx : z≤x) :
    chosenHarmonic (fun p => p≤y ∨ z<p) x =
      harmonicPrimes y+harmonicPrimes x-harmonicPrimes z := by
  classical
  have hv : chosenHarmonic (fun p => p≤y ∨ z<p) x =
      chosenHarmonic (fun p => p≤y) x+harmonicPrimes x-chosenHarmonic (fun p => p≤z) x := by
    simp only [chosenHarmonic,weightOn,harmonicPrimes,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h₁ : p≤y
    · simp [assigned,h₁,h₁.trans hyz]
    · by_cases h₂ : p≤z
      · simp [assigned,h₁,h₂,not_lt_of_ge h₂]
      · simp [assigned,h₁,h₂,lt_of_not_ge h₂]
  rw [hv,harmonic_prefix (hyz.trans hzx),harmonic_prefix hzx]

theorem harmonic_complement (f : ℕ → Prop) (x : ℕ) :
    chosenHarmonic (fun p => ¬f p) x = harmonicPrimes x-chosenHarmonic f x := by
  classical
  simp only [chosenHarmonic,weightOn,harmonicPrimes,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : f p <;> simp [assigned,h]

theorem harmonic_total_ratio (m : PrimeHarmonicMertens) :
    Tendsto (fun x => harmonicPrimes x/loglog x) atTop (𝓝 1) := by
  apply harmonic_cutoff_ratio (f := id) (a := 1) tendsto_id _ m
  simp only [id_eq,Real.rpow_one]
  refine (tendsto_const_nhds (x := (1:ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
  exact (div_self (Real.log_pos (by exact_mod_cast hx)).ne').symm

theorem previous_harmonic_vanishes (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hpos : ∀ j, 0<loglog (x j))
    (hg : ∀ j : ℕ, ((j:ℝ)+1)*loglog (x j)≤loglog (x (j+1)))
    (m : PrimeHarmonicMertens) :
    Tendsto (fun j => harmonicPrimes (x j)/loglog (x (j+1))) atTop (𝓝 0) := by
  have hj : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun j => loglog (x j)/loglog (x (j+1))) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hj.inv_tendsto_atTop
    · exact Eventually.of_forall (fun j => div_nonneg (hpos j).le (hpos (j+1)).le)
    · exact Eventually.of_forall (fun j => by
        change loglog (x j)/loglog (x (j+1)) ≤ ((j:ℝ)+1)⁻¹
        rw [← one_div]
        apply (div_le_div_iff₀ (hpos (j+1)) (by positivity)).2
        simpa only [one_mul,mul_one,mul_comm] using hg j)
  have hr := ((harmonic_total_ratio m).comp hx).mul hz
  rw [mul_zero] at hr
  refine hr.congr' (Eventually.of_forall (fun j => ?_))
  change harmonicPrimes (x j)/loglog (x j)*(loglog (x j)/loglog (x (j+1))) = _
  field_simp [(hpos j).ne']

end BalancedPrimeMass
end

/- BalancedSharpness -/
section
open Filter Topology
namespace BalancedPrimeMass

noncomputable def countProduct (f : ℕ→Prop) (x : ℕ) : ℝ :=
  (countSupported f x:ℝ)*countSupported (fun p => ¬f p) x * Real.log (x:ℝ)/(x:ℝ)^2

theorem product_colors {x z : ℕ} (s : ℕ → Finset ℕ) (β : ℝ)
    (f : ℕ → Prop) (hz : z=cutoffZ β x)
    (h : ∀ p, Nat.Prime p → p≤x → (f p ↔ p∈s x ∨ z<p)) :
    countProduct f x = qrProductRatio s β x := by
  subst z
  have hq : countSupported f x = countSupported (fun p => p∈s x ∨ cutoffZ β x<p) x :=
    constrained_counts_congr _ _ _ h
  have hr : countSupported (fun p => ¬f p) x =
      countSupported (fun p => p≤cutoffZ β x ∧ p∉s x) x := by
    apply constrained_counts_congr
    intro p hp hx
    rw [h p hp hx, not_or, not_lt]
    exact and_comm
  unfold countProduct
  rw [hq,hr]
  rfl

theorem moving_balanced_sharpness {α : ℝ} (hα : 0<α) (hα1 : α<1)
    (pnt : Tendsto πratio atTop (𝓝 1)) (mL : PrimeLogMoment)
    (mP : PrimeProductBound) (mH : PrimeReciprocalBound) (m : PrimeHarmonicMertens) :
    ∃ f : ℕ → ℕ → Prop,
      Tendsto (fun x => countProduct (f x) x) atTop (𝓝 1) ∧
      Tendsto (fun x => chosenHarmonic (f x) x/loglog x) atTop (𝓝 α) ∧
      Tendsto (fun x => chosenHarmonic (fun p => ¬f x p) x/loglog x) atTop (𝓝 (1-α)) := by
  let β := (α+1)/2
  have hαβ : α<β := by dsimp [β]; linarith
  have hβ : β<1 := by dsimp [β]; linarith
  let f := fun x p => p≤lowCutoff α x ∨ cutoffZ β x<p
  let s := fun x => Nat.primesLE (lowCutoff α x)
  have hS : ∀ᶠ x in atTop, ∀ p∈s x, Nat.Prime p ∧ p≤⌊middleScale α x⌋₊ :=
    Eventually.of_forall (fun x p hp => ⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hp).1⟩)
  have hq := (harmonic_moving_limits hα hβ m).1
  have ht := harmonic_total_ratio m
  have hf : Tendsto (fun x => chosenHarmonic (f x) x/loglog x) atTop (𝓝 α) := by
    refine hq.congr' ?_
    filter_upwards [actual_low_cutoff hα hαβ hβ, actual_middle_scale (hα.trans hαβ) hβ] with x hxy hx
    rw [harmonic_outer (show lowCutoff α x≤cutoffZ β x from hxy.2)
      (show cutoffZ β x≤x from (integer_cutoff_window hx.1 hx.2).2.1)]
  refine ⟨f, ?_, hf, ?_⟩
  · refine (actual_product_limit hα hαβ hβ _ hS pnt mL mP mH).congr'
      (Eventually.of_forall (fun x => (product_colors s β (f x) rfl ?_).symm))
    intro p hp _
    simp [f,s,Nat.mem_primesLE,hp]
  · refine (ht.sub hf).congr' (Eventually.of_forall (fun x => ?_))
    simp only [← sub_div,harmonic_complement]

theorem fixed_balanced_sharpness {α : ℝ} (hα : 0<α) (hα1 : α<1)
    (pnt : Tendsto πratio atTop (𝓝 1)) (mL : PrimeLogMoment)
    (mP : PrimeProductBound) (mH : PrimeReciprocalBound) (m : PrimeHarmonicMertens) :
    ∃ (f : ℕ → Prop) (x : ℕ → ℕ), StrictMono x ∧ Tendsto x atTop atTop ∧
      Tendsto (fun j => countProduct f (x j)) atTop (𝓝 1) ∧
      Tendsto (fun j => chosenHarmonic f (x j)/loglog (x j)) atTop (𝓝 α) ∧
      Tendsto (fun j => chosenHarmonic (fun p => ¬f p) (x j)/loglog (x j)) atTop (𝓝 (1-α)) := by
  let β := (α+1)/2
  have hαβ : α<β := by dsimp [β]; linarith
  have hβ : β<1 := by dsimp [β]; linarith
  obtain ⟨x,hxm,hx,hxy,hxp,hg⟩ := rapidlyGrowingCutoffs hα
  let y := fun j => lowCutoff α (x j)
  let z := fun j => cutoffZ β (x j)
  have hex (p : ℕ) : ∃ j,p≤x j := (hx.eventually_ge_atTop p).exists
  let f := fixedPartition x y z hex
  let w := fun j => x (j+1)
  have hw : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun j => hxm.monotone (Nat.le_succ j)) hx
  have hwm : StrictMono w := fun i j hij => hxm (Nat.succ_lt_succ hij)
  let s := fun n => selectedPrimes f (lowCutoff α n)
  have hs : ∀ᶠ x in atTop, ∀ p∈s x, Nat.Prime p ∧ p≤⌊middleScale α x⌋₊ :=
    Eventually.of_forall (fun x p hp => ⟨(selectedPrimes_iff.mp hp).2.1,(selectedPrimes_iff.mp hp).1⟩)
  have hcut := hw.eventually (actual_low_cutoff hα hαβ hβ)
  have hmid := hw.eventually (actual_middle_scale (hα.trans hαβ) hβ)
  have hProd : Tendsto (fun j => countProduct f (w j)) atTop (𝓝 1) := by
    refine ((actual_product_limit hα hαβ hβ _ hs pnt mL mP mH).comp hw).congr' ?_
    filter_upwards [hcut] with j hj
    apply Eq.symm
    apply product_colors s β f rfl
    intro p hp hpw
    have hc := stage_colors hxm.monotone hex (hxy j).le
      (show y (j+1)≤z (j+1) from hj.2) hpw
    simpa only [s,selectedPrimes_iff,hp,true_and] using hc
  let base := fun j => (harmonicPrimes (y (j+1))+harmonicPrimes (w j)-
    harmonicPrimes (z (j+1)))/loglog (w j)
  have hbase : Tendsto base atTop (𝓝 α) := (harmonic_moving_limits hα hβ m).1.comp hw
  have hprev := previous_harmonic_vanishes x hx hxp hg m
  have hd : Tendsto (fun j => base j-chosenHarmonic f (w j)/loglog (w j)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hprev
    · filter_upwards [hcut,hmid] with j hy hz
      have hyz : y (j+1)≤z (j+1) := hy.2
      have hzx : z (j+1)≤w j := (integer_cutoff_window hz.1 hz.2).2.1
      have hh := (fixed_weight_discrepancy x y z hxm.monotone hex j (hxy j).le hyz
        (Nat.primesLE (w j)) (fun p hp => (Nat.mem_primesLE.mp hp).1) (fun p => (1:ℝ)/p)
        (fun _ => by positivity)).1
      change 0≤(harmonicPrimes (y (j+1))+harmonicPrimes (w j)-harmonicPrimes (z (j+1)))/loglog (w j)
        -chosenHarmonic f (w j)/loglog (w j)
      rw [← sub_div,← harmonic_outer hyz hzx]
      exact div_nonneg hh (hxp _).le
    · filter_upwards [hcut,hmid] with j hy hz
      have hyz : y (j+1)≤z (j+1) := hy.2
      have hzx : z (j+1)≤w j := (integer_cutoff_window hz.1 hz.2).2.1
      have hh := (fixed_weight_discrepancy x y z hxm.monotone hex j (hxy j).le hyz
        (Nat.primesLE (w j)) (fun p hp => (Nat.mem_primesLE.mp hp).1) (fun p => (1:ℝ)/p)
        (fun _ => by positivity)).2
      change _ ≤ chosenHarmonic (fun p => p≤x j) (w j) at hh
      rw [harmonic_prefix (hxm.monotone (Nat.le_succ j))] at hh
      change (harmonicPrimes (y (j+1))+harmonicPrimes (w j)-harmonicPrimes (z (j+1)))/loglog (w j)
        -chosenHarmonic f (w j)/loglog (w j) ≤ _
      rw [← sub_div,← harmonic_outer hyz hzx]
      exact div_le_div_of_nonneg_right hh (hxp _).le
  have hcolor : Tendsto (fun j => chosenHarmonic f (w j)/loglog (w j)) atTop (𝓝 α) := by
    have tt := hbase.sub hd
    rw [sub_zero] at tt
    simpa only [sub_sub_cancel] using tt
  refine ⟨f,w,hwm,hw,hProd,hcolor,?_⟩
  refine (((harmonic_total_ratio m).comp hw).sub hcolor).congr' (Eventually.of_forall (fun j => ?_))
  simp only [Function.comp_def,← sub_div,harmonic_complement]

end BalancedPrimeMass
end

#print axioms BalancedPrimeMass.moving_balanced_sharpness
#print axioms BalancedPrimeMass.fixed_balanced_sharpness
