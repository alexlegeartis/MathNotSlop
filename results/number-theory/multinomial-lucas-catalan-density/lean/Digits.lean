import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open Finset
namespace LucasDensity

def high (p q : ℕ) : ℕ := if (p+1)/2 ≤ q % p then 1 else 0
def H (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, q => high p q + H p m (q/p)
def w (p d : ℕ) : ℕ := if (p+1)/2 ≤ d then 1 else 2
def W (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, q => w p (q%p) * W p m (q/p)

theorem H_le (p m q : ℕ) : H p m q ≤ m := by
  induction m generalizing q with
  | zero => simp [H]
  | succ m ih =>
    rw [H]
    unfold high
    split_ifs <;> have := ih (q/p) <;> omega

theorem H_mod (p m q : ℕ) : H p m (q%p^m) = H p m q := by
  induction m generalizing q with
  | zero => simp [H]
  | succ m ih =>
    rw [H,H, pow_succ' p m, Nat.mod_mul_right_div_self, ih]
    simp [high, Nat.mod_mul_right_mod]

theorem H_sum (p m q : ℕ) : H p m q = ∑ j ∈ range m, high p (q/p^j) := by
  induction m generalizing q with
  | zero => simp [H]
  | succ m ih =>
    rw [H, ih, sum_range_succ']
    simp only [pow_zero, Nat.div_one, pow_succ' p, ← Nat.div_div_eq_div_mul, add_comm]

theorem W_eq (p m q : ℕ) : W p m q = 2^(m-H p m q) := by
  induction m generalizing q with
  | zero => simp [H,W]
  | succ m ih =>
    rw [W, H, ih]
    unfold w high
    have hh := H_le p m (q/p)
    split_ifs
    · rw [one_mul]
      congr 1 <;> omega
    · rw [show m+1-(0+H p m (q/p)) = 1+(m-H p m (q/p)) by omega, pow_add]
      simp

theorem weight_one (p : ℕ) (hp : 2 ≤ p) :
    ∑ d ∈ range p, w p d = p + (p+1)/2 := by
  let c := (p+1)/2
  have hc : c ≤ p := by omega
  calc
    _ = ∑ d ∈ range p, (1 + if d < c then 1 else 0) := by
      apply sum_congr rfl
      intro d hd
      unfold w c
      split_ifs <;> omega
    _ = p + c := by
      rw [sum_add_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      congr 1
      rw [← sum_filter]
      have hset : (range p).filter (fun d => d < c) = range c := by
        ext d; simp; omega
      rw [hset]
      simp

theorem weight_total (p m : ℕ) (hp : 2 ≤ p) :
    ∑ q ∈ range (p^m), W p m q = (p+(p+1)/2)^m := by
  induction m with
  | zero => simp [W]
  | succ m ih =>
    rw [pow_succ p m, ← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ q : Fin (p^m) × Fin p, W p (m+1) (finProdFinEquiv q).val := by
        exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
      _ = ∑ q : Fin (p^m), ∑ d : Fin p, w p d.val * W p m q.val := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro q _
        apply sum_congr rfl
        intro d _
        simp [finProdFinEquiv, W, Nat.add_mul_div_left _ _ (by omega : 0 < p),
          Nat.div_eq_of_lt d.isLt, Nat.mod_eq_of_lt d.isLt]
      _ = (p+(p+1)/2)^(m+1) := by
        simp_rw [← sum_mul, Fin.sum_univ_eq_sum_range] 
        rw [weight_one p hp, ← mul_sum, Fin.sum_univ_eq_sum_range, ih, pow_succ']
  
def poor (p m k : ℕ) : Finset ℕ := (range (p^m)).filter (fun q => H p m q ≤ k)

theorem poor_bound (p k : ℕ) (hp : 2 ≤ p) :
    2^k * (poor p (8*k) k).card ≤ p^(8*k) := by
  have hw : (poor p (8*k) k).card * 2^(7*k) ≤ (p+(p+1)/2)^(8*k) := by
    calc
      _ = ∑ q ∈ poor p (8*k) k, 2^(7*k) := by simp
      _ ≤ ∑ q ∈ poor p (8*k) k, W p (8*k) q := by
        apply sum_le_sum
        intro q hq
        rw [W_eq]
        have hh := (mem_filter.mp hq).2
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ ∑ q ∈ range (p^(8*k)), W p (8*k) q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := weight_total _ _ hp
  have hb : 3*(p+(p+1)/2) ≤ 5*p := by omega
  have hpow := Nat.pow_le_pow_left hb (8*k)
  have hc : 3^(8*k) * ((poor p (8*k) k).card * 2^(7*k)) ≤ (5*p)^(8*k) := by
    have h' := Nat.mul_le_mul_left (3^(8*k)) hw
    rw [← mul_pow] at h'
    exact h'.trans hpow
  have hconst : (2*5^8 : ℕ) ≤ 3^8*2^7 := by decide
  have hcc : 2^k*5^(8*k) ≤ 3^(8*k)*2^(7*k) := by
    simpa only [mul_pow,pow_mul] using Nat.pow_le_pow_left hconst k
  -- Cancel the positive remaining factor after multiplying the count bound by 2^k.
  have hc' := Nat.mul_le_mul_left (2^k) hc
  rw [mul_pow] at hc'
  have hc'' : 2^k * (5^(8*k) * p^(8*k)) ≤
      (3^(8*k) * 2^(7*k)) * p^(8*k) := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (p^(8*k)) hcc
  have hd : (3^(8*k)*2^(7*k)) * (2^k*(poor p (8*k) k).card) ≤
      (3^(8*k)*2^(7*k))*p^(8*k) := by
    calc
      _ = 2^k * (3^(8*k) * ((poor p (8*k) k).card * 2^(7*k))) := by ring
      _ ≤ _ := hc'.trans hc''
  exact (Nat.le_of_mul_le_mul_left hd (by positivity))

end LucasDensity
