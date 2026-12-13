import Allocation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Finset
open scoped BigOperators
namespace Erdos945

def primesLE (k : ℕ) := (range (k+1)).filter Nat.Prime
def smallModulus (k : ℕ) := ∏ p ∈ primesLE (16*k), p^(Nat.log p k+1)

theorem block_from_partition_dictionary (k S U : ℕ) (hk : 0 < k) (hU : 0 < U)
    (D : Finset (Multiset ℕ)) (hD : k ≤ D.card)
    (parts : ∀ l ∈ D, ∀ q ∈ l, q.Prime ∧ q ≠ 2)
    (size : ∀ l ∈ D, l.sum = S)
    (pool : Finset ℕ) (hp : ∀ p ∈ pool, 16*k < p ∧ p.Prime ∧ p ≤ U)
    (hc : k*S ≤ pool.card) :
    let B := smallModulus k * U^(k*S)
    ∃ n : ℕ, n+k ≤ B*(100*k^2*B)+k ∧
      Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ) := by
  classical
  let b (i : ℕ) := oddPart ((i+1).divisors.card)
  have hb (i : ℕ) : 0 < b i := by
    apply Nat.ordCompl_pos
    exact (card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩).ne'
  let products := D.image Multiset.prod
  have hh : k ≤ products.card := by
    rw [show products = D.image Multiset.prod from rfl, card_image_of_injOn]
    · exact hD
    · exact primeMultiset_prod_inj D (fun l hl q hq => (parts l hl q hq).1)
  obtain ⟨v,hv,hi⟩ := choose_labels k products b hb hh
  have choose (i : ℕ) (h : i ∈ Icc 1 k) : ∃ l ∈ D, l.prod = v (i-1) := by
    have := mem_Icc.1 h
    exact mem_image.1 (hv (i-1) (by omega))
  let L (i : ℕ) : Multiset ℕ := if h : i ∈ Icc 1 k then (choose i h).choose else 0
  have hz (i : ℕ) (h : i ∈ Icc 1 k) : L i ∈ D ∧ (L i).prod = v (i-1) := by
    simpa only [L,dif_pos h] using (choose i h).choose_spec
  have hj : Set.InjOn (fun i => oddPart i.divisors.card*(L i).toList.prod)
      (Icc 1 k : Finset ℕ) := by
    intro x hx y hy he
    have hx' := mem_Icc.1 hx
    have hy' := mem_Icc.1 hy
    simp only [Multiset.prod_toList,(hz x hx).2,(hz y hy).2] at he
    have hx1 : x-1+1=x := by omega
    have hy1 : y-1+1=y := by omega
    have hhj := hi (mem_range.2 (show x-1<k by omega))
      (mem_range.2 (show y-1<k by omega)) (by simpa only [b,hx1,hy1] using he)
    omega
  apply small_prod_high_bound k U (fun i => (L i).toList) hk hU _ hj pool hp S _ hc
  · intro i hi q hq
    have hhq := parts (L i) (hz i hi).1 q (Multiset.mem_toList.1 hq)
    exact ⟨hhq.1.two_le, fun h => hhq.2 ((hhq.1.dvd_iff_eq (by decide)).1 h)⟩
  · intro i hi
    simpa only [Multiset.sum_toList] using size (L i) (hz i hi).1

theorem log_smallModulus (k : ℕ) (hk : 0 < k) :
    Real.log (smallModulus k) ≤ (primesLE k).card*Real.log k +
      ∑ p ∈ primesLE (16*k), Real.log p := by
  have hprime (r p : ℕ) (hp : p ∈ primesLE r) : p.Prime := (mem_filter.1 hp).2
  have hmem (r p : ℕ) : p ∈ primesLE r ↔ p ≤ r ∧ p.Prime := by
    simp [primesLE]
  unfold smallModulus
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul, sum_add_distrib]
    apply add_le_add_left
    calc
      _ ≤ ∑ p ∈ primesLE (16*k), (if p ∈ primesLE k then Real.log k else 0) := by
        apply sum_le_sum
        intro p hp
        by_cases h : p≤k
        · rw [if_pos ((hmem k p).2 ⟨h,hprime _ _ hp⟩)]
          rw [← Real.log_pow, ← Nat.cast_pow]
          exact Real.log_le_log (by exact_mod_cast pow_pos (hprime _ _ hp).pos _)
            (by exact_mod_cast Nat.pow_log_le_self p hk.ne')
        · have hd : p ∉ primesLE k := by simp [hmem,h]
          simp [Nat.log_of_lt (by omega : k < p), hd]
      _ = _ := by
        rw [← sum_filter]
        have he : (primesLE (16*k)).filter (· ∈ primesLE k) = primesLE k := by
          ext p
          simp only [mem_filter,hmem]
          exact ⟨And.right, fun h => ⟨⟨by omega, h.2⟩, h⟩⟩
        rw [he, sum_const, nsmul_eq_mul]
  · intro p hp
    exact_mod_cast pow_ne_zero (Nat.log p k+1) (hprime _ _ hp).ne_zero


theorem block_with_log_budget (k S U : ℕ) (hk : 0 < k) (hU : 0 < U)
    (D : Finset (Multiset ℕ)) (hD : k ≤ D.card)
    (parts : ∀ l ∈ D, ∀ q ∈ l, q.Prime ∧ q ≠ 2)
    (size : ∀ l ∈ D, l.sum = S)
    (pool : Finset ℕ) (hp : ∀ p ∈ pool, 16*k < p ∧ p.Prime ∧ p ≤ U)
    (hc : k*S ≤ pool.card) :
    ∃ n : ℕ, Real.log (n+k : ℕ) ≤
      Real.log 101+2*Real.log k+2*((primesLE k).card*Real.log k +
        (∑ p ∈ primesLE (16*k), Real.log p)+(k:ℝ)*(S:ℝ)*Real.log U) ∧
      Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ) := by
  let B := smallModulus k * U^(k*S)
  obtain ⟨n,hn,hi⟩ := block_from_partition_dictionary k S U hk hU D hD parts size pool hp hc
  change n+k ≤ B*(100*k^2*B)+k at hn
  have hm : 0 < smallModulus k := by
    unfold smallModulus
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (mem_filter.1 hp).2.ne_zero)
  have hB : 0 < B := by exact Nat.mul_pos hm (pow_pos hU _)
  have h₁ : k ≤ k^2*B^2 := by
    calc
      _ ≤ k^2 := by rw [pow_two]; simpa using Nat.mul_le_mul_right k (show 1≤k from hk)
      _ ≤ _ := by simpa using Nat.mul_le_mul_left (k^2) (Nat.succ_le_of_lt (pow_pos hB 2))
  have h₂ : (n+k) ≤ 101*k^2*B^2 := by nlinarith
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hn' : (0:ℝ)<(n+k:ℕ) := by exact_mod_cast Nat.add_pos_right n hk
  have hm' : (0:ℝ)<smallModulus k := by exact_mod_cast hm
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hu' : (0:ℝ)<U := by exact_mod_cast hU
  have HL := Real.log_le_log hn' (show ((n+k:ℕ):ℝ) ≤ ((101*k^2*B^2:ℕ):ℝ) by exact_mod_cast h₂)
  push_cast at HL
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at HL
  have LB : Real.log B = Real.log (smallModulus k)+(k:ℝ)*(S:ℝ)*Real.log U := by
    dsimp [B]
    push_cast
    rw [Real.log_mul hm'.ne' (by positivity), Real.log_pow]
    push_cast
    rfl
  rw [LB] at HL
  refine ⟨n, ?_, hi⟩
  push_cast
  norm_num at HL
  linarith [log_smallModulus k hk]

#print axioms block_from_partition_dictionary
#print axioms log_smallModulus
#print axioms block_with_log_budget
end Erdos945
