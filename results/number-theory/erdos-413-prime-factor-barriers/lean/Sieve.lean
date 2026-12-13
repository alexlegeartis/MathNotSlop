import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Associated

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

#print axioms exact_sieve
end BalancedPrimeMass
