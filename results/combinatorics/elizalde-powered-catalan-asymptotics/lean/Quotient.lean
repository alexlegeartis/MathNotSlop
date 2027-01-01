import Product
import Tree
import Mathlib.Order.Interval.Finset.Nat
namespace PoweredCatalan
open scoped BigOperators
open Finset
noncomputable section

def denom : ℕ→ℝ
  | 0 => Q 0 0
  | n+1 => Q (n+1) 0-Q n 1
def b (n:ℕ) : ℝ := Q n 1
def f (n:ℕ) : ℝ := g n 1
lemma denom0 : denom 0=Real.exp 1 := Q_const 0
lemma b0 : b 0=Real.exp 1 := Q_const 1
lemma f_count (n:ℕ) : f n=(p (n+1):ℝ) := by rw [f,p_succ_eq_g]

/-- Difference of successive Q_j equations telescopes to the exact production equation. -/
lemma Q_equation (n j:ℕ) : Q (n+1) j=denom (n+1)+Q n (j+1)+∑ i∈range (j+1),(i:ℝ)*Q n i := by
  induction j with
  | zero=>simp [denom]
  | succ j ih=>
    rw [Q_step,ih,sum_range_succ _ (j+1),Nat.cast_add,Nat.cast_one]
    ring

def conv (n j:ℕ) : ℝ := ∑ i∈range (n+1),denom i*(g (n-i) j:ℝ)

/-- The coefficient-level quotient identity Q_j = D G_j, with the
production sums computed directly, rather than assuming any formal division. -/
theorem coeff_identity (n j:ℕ) : conv n j=Q n j := by
  induction n generalizing j with
  | zero=>simp [conv,g,denom,Q_const]
  | succ n ih=>
    unfold conv
    rw [sum_range_succ]
    simp only [Nat.sub_self,g,Nat.cast_one,mul_one]
    rw [Q_equation]
    have he (i:ℕ) (hi:i∈range (n+1)) :
        denom i*(g (n+1-i) j:ℝ)=
        denom i*(g (n-i) (j+1):ℝ)+∑ k∈range (j+1),denom i*((k:ℝ)*(g (n-i) k:ℝ)) := by
      have hh:i≤n := by have := mem_range.mp hi;omega
      rw [show n+1-i=n-i+1 by omega,g,Nat.cast_add,Nat.cast_sum,mul_add,mul_sum]
      simp only [Nat.cast_mul]
    rw [sum_congr rfl he,sum_add_distrib]
    change (conv n (j+1)+∑ i∈range (n+1),∑ k∈range (j+1),denom i*((k:ℝ)*(g (n-i) k:ℝ)))+denom (n+1)=_
    have H : (∑ i∈range (n+1),∑ k∈range (j+1),denom i*((k:ℝ)*(g (n-i) k:ℝ)))=
        ∑ k∈range (j+1),(k:ℝ)*conv n k := by
      rw [sum_comm]
      unfold conv
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro i _
      ring
    rw [H]
    simp_rw [ih]
    ring

lemma interval_erase (n:ℕ) : Icc 1 n=(range (n+1)).erase 0 := by
  ext i
  simp only [mem_Icc,mem_erase,mem_range]
  omega

theorem denom_recurrence (n:ℕ) :
    Real.exp 1 * f n=b n-∑ i∈Icc 1 n,denom i*f (n-i) := by
  have H := coeff_identity n 1
  unfold conv at H
  rw [←sum_erase_add _ _ (by simp : 0∈range (n+1)),←interval_erase] at H
  change (∑ i∈Icc 1 n,denom i*f (n-i))+denom 0*(g (n-0) 1:ℝ)=b n at H
  rw [Nat.sub_zero,denom0] at H
  change _ + Real.exp 1*f n = _ at H
  linarith
end
end PoweredCatalan
