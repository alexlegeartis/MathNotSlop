import ArbitraryPositive
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false
noncomputable section
open Set Function
open scoped BigOperators
namespace Solenoid

/-- All-pairs inverse-limit coherence is exactly the usual successive
bonding map condition, for any denominator exhaustion. -/
theorem coherence_iff_adjacent (D:Denoms)(x:ℕ→T):
    x∈subgroup D ↔ ∀ n:ℕ,(D.d (n+1)/D.d n) • x (n+1)=x n:=by
  constructor
  · intro h n
    exact h n (n+1) (Nat.le_succ n)
  · intro h i j hij
    change (D.d j/D.d i) • x j=x i
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hij
    clear hij
    induction k with
    | zero=>simp [Nat.div_self (D.pos i)]
    | succ k ih=>
      change (D.d (i+k+1)/D.d i) • x (i+k+1)=x i
      rw [quotient_trans D (show i ≤ i+k from by omega) (Nat.le_succ (i+k)),mul_comm,←smul_smul,h (i+k)]
      exact ih

structure PrimeSeq where
  p : ℕ→ℕ
  prime : ∀ n,(p n).Prime

def primeChain (P:PrimeSeq):Denoms where
  d n:=∏ k∈Finset.range n,P.p k
  d0:=by simp
  pos n:=Finset.prod_pos fun i _=>(P.prime i).pos
  dvd {i j} hij:=by
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr hij)

lemma prime_chain_unbounded (P:PrimeSeq):Unbounded (primeChain P):=by
  intro b
  have H:∀ n:ℕ,n+1≤(primeChain P).d n:=by
    intro n;induction n with
    | zero=>simp [primeChain]
    | succ n ih=>
      change n+1+1≤∏ k∈Finset.range (n+1),P.p k
      rw [Finset.prod_range_succ]
      change n+1+1≤(primeChain P).d n*P.p n
      have hh:2*(primeChain P).d n≤(primeChain P).d n*P.p n:=by
        calc
          _≤P.p n*(primeChain P).d n:=Nat.mul_le_mul_right _ (P.prime n).two_le
          _=_:=Nat.mul_comm _ _
      omega
  exact ⟨b,by have h:=H b;omega⟩

lemma prime_ratio (P:PrimeSeq){N n:ℕ}(hn:N≤n):
    (primeChain P).d n/(primeChain P).d N=∏ k∈Finset.Ico N n,P.p k:=by
  apply Nat.eq_of_mul_eq_mul_right ((primeChain P).pos N)
  rw [quotient_mul (primeChain P) hn,mul_comm]
  exact (Finset.prod_range_mul_prod_Ico P.p hn).symm

/-- Literal removal of two possibly different finite prefixes, with
remaining prime supports disjoint. -/
def DisjointTails (P Q:PrimeSeq):Prop:=
  ∃ N M:ℕ,∀ k≥N,∀ l≥M,P.p k≠Q.p l

theorem prime_tail_iff (P Q:PrimeSeq):PairTail (primeChain P) (primeChain Q)↔DisjointTails P Q:=by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,N,fun k hk l hl hkl=>?_⟩
    let n:=max (k+1) (l+1)
    have hn:N≤n:=by dsimp[n];omega
    have hc:=hN n hn
    rw [prime_ratio P hn,prime_ratio Q hn,Nat.coprime_prod_left_iff] at hc
    have hk':k∈Finset.Ico N n:=Finset.mem_Ico.mpr ⟨hk,by dsimp[n];omega⟩
    have hl':l∈Finset.Ico N n:=Finset.mem_Ico.mpr ⟨hl,by dsimp[n];omega⟩
    have hh:= (Nat.coprime_prod_right_iff.mp (hc k hk')) l hl'
    rw [←hkl,Nat.coprime_self] at hh
    exact (P.prime k).ne_one hh
  · rintro ⟨N,M,h⟩
    let L:=max N M
    refine ⟨L,fun n hn=>?_⟩
    rw [prime_ratio P hn,prime_ratio Q hn,Nat.coprime_prod_left_iff]
    intro k hk
    rw [Nat.coprime_prod_right_iff]
    intro l hl
    have hk':N≤k:=(le_max_left N M).trans (Finset.mem_Ico.mp hk).1
    have hl':M≤l:=(le_max_right N M).trans (Finset.mem_Ico.mp hl).1
    apply (P.prime k).coprime_iff_not_dvd.mpr
    intro hd
    exact h k hk' l hl' ((Nat.prime_dvd_prime_iff_eq (P.prime k) (Q.prime l)).mp hd)

/-- Full prime-presentation criterion exactly as stated, for arbitrary I. -/
theorem literal_classification {I:Type*}(P:I→PrimeSeq):
    Fupcon (fun i=>primeChain (P i)) ↔ ∀ i j:I,i≠j→DisjointTails (P i) (P j):=by
  rw [classification_tail _ (fun i=>prime_chain_unbounded (P i))]
  constructor <;> intro H i j h
  · exact (prime_tail_iff _ _).mp (H i j h)
  · exact (prime_tail_iff _ _).mpr (H i j h)

lemma geom_ratio_succ (b:ℕ)(hb:0<b)(N:ℕ):
    (geom b hb).d (N+1)/(geom b hb).d N=b:=by
  change b^(N+1)/b^N=b
  rw [pow_succ,mul_comm]
  exact Nat.mul_div_cancel _ (pow_pos hb _)

lemma stationary_tail_iff (a b:ℕ)(ha:0<a)(hb:0<b):
    PairTail (geom a ha) (geom b hb)↔Nat.Coprime a b:=by
  constructor
  · rintro ⟨N,hN⟩
    have H:=hN (N+1) (Nat.le_succ N)
    rw [geom_ratio_succ,geom_ratio_succ] at H
    exact H
  · intro hc
    refine ⟨0,fun n hn=>?_⟩
    change Nat.Coprime (a^n/a^0) (b^n/b^0)
    simp only [pow_zero,Nat.div_one]
    exact (hc.pow_left n).pow_right n

theorem stationary_classification {I:Type*}(b:I→ℕ)(hb:∀ i,2≤b i):
    Fupcon (fun i=>geom (b i) (by have h:=hb i;omega))↔
      ∀ i j:I,i≠j→Nat.Coprime (b i) (b j):=by
  rw [classification_tail _ (fun i=>geom_unbounded (hb i))]
  constructor <;> intro H i j hij
  · exact (stationary_tail_iff _ _ _ _).mp (H i j hij)
  · exact (stationary_tail_iff _ _ _ _).mpr (H i j hij)

#print axioms coherence_iff_adjacent
#print axioms literal_classification
#print axioms stationary_classification
end Solenoid
