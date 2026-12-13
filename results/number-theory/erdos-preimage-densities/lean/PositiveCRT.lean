import MomentOffsetTail
import Mathlib.Data.Nat.ChineseRemainder

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem finite_prime_power_crt (s : Finset ℕ) (e a : ℕ → ℕ)
    (hp : ∀ p∈s, p.Prime) (he : ∀ p∈s, 0<e p) :
    ∃ L x : ℕ, 0<L ∧ x<L ∧ L.primeFactors=s ∧
      (∀ p∈s, L.factorization p=e p) ∧ (∀ p∈s, x ≡ a p [MOD p^e p]) := by
  let m (p : ℕ) := p^e p
  let L := ∏ p∈s, m p
  have hn : ∀ p∈s, m p≠0 := fun p h => pow_ne_zero _ (hp p h).ne_zero
  have hL : 0<L := Finset.prod_pos (fun p h => Nat.pos_of_ne_zero (hn p h))
  have hpair : Set.Pairwise (s : Set ℕ) (fun x y => Nat.Coprime (m x) (m y)) := by
    intro p hp' q hq' hnq
    exact ((((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hnq).pow_left _).pow_right _)
  let x := Nat.chineseRemainderOfFinset a m s hn hpair
  have hfac (p : ℕ) : L.factorization p = if p∈s then e p else 0 := by
    change (∏ q∈s, m q).factorization p=_
    rw [Nat.factorization_prod_apply hn]
    rw [←Finset.sum_ite_eq']
    apply Finset.sum_congr rfl
    intro q hq
    simp only [m,Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
    by_cases h : q=p
    · subst q
      simp [(hp p hq).factorization_self]
    · have h0 : q.factorization p=0 := by
        have K := (hp q hq).factorization
        rw [K,Finsupp.single_eq_of_ne (Ne.symm h)]
      simp [h,Ne.symm h,h0]
  have hps : L.primeFactors=s := by
    ext p
    change p∈L.factorization.support ↔ _
    rw [Finsupp.mem_support_iff,hfac]
    by_cases h : p∈s
    · simp [h,(he p h).ne']
    · simp [h]
  exact ⟨L,x,hL,Nat.chineseRemainderOfFinset_lt_prod a m hn hpair,hps,
    fun p h=>by simp [hfac,h],x.2⟩

theorem residue_card_exact (m c M : ℕ) (hm : 0<m) :
    ((Finset.range (m*M)).filter fun y => y ≡ c [MOD m]).card=M := by
  calc
    _ = (Finset.range M).card := by
      symm
      apply Finset.card_bij (fun i _ => m*i+c%m)
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr ?_,?_⟩
        · have hb := Nat.mod_lt c hm
          have hmul := Nat.mul_le_mul_left m (show i+1≤M by omega)
          rw [Nat.mul_succ] at hmul
          omega
        · change (m*i+c%m)%m=c%m
          simp [Nat.add_mod]
      · intro i hi j hj he
        have H : m*i=m*j := Nat.add_right_cancel he
        exact Nat.eq_of_mul_eq_mul_left hm H
      · intro y hy
        obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
        have hy' := Finset.mem_range.mp hy
        have hd : y/m<M := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hy')
        refine ⟨y/m,Finset.mem_range.mpr hd,?_⟩
        change y%m=c%m at hc
        rw [←hc,add_comm,Nat.mod_add_div]
    _ = _ := Finset.card_range _

#print axioms finite_prime_power_crt
#print axioms residue_card_exact
end ErdosMultiplicity
