import Profile
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy

def binomMass (r : ℝ) (n k : ℕ) : ℝ := (n.choose k:ℝ)*r^(n-k)*(r-1)^k

def B (r : ℝ) (n : ℕ) : ℕ→ℝ
  | 0 => 1
  | k+1 => (r-1)^(k+1)*∑ j∈range n,(j.choose k:ℝ)*r^(j-k)

@[simp] lemma B_zero (r : ℝ) (n : ℕ) : B r n 0=1 := rfl
lemma B_succ (r : ℝ) (n k : ℕ) : B r n (k+1)=(r-1)^(k+1)*∑ j∈range n,(j.choose k:ℝ)*r^(j-k) := rfl
lemma B_n_succ (r : ℝ) (n k : ℕ) :
    B r (n+1) (k+1)=B r n (k+1)+(r-1)^(k+1)*(n.choose k:ℝ)*r^(n-k) := by
  simp only [B_succ,sum_range_succ,mul_add,mul_assoc]
lemma B_outside (r : ℝ) {k n : ℕ} (h : n<k+1) : B r n (k+1)=0 := by
  rw [B_succ]
  have he : ∑ j∈range n,(j.choose k:ℝ)*r^(j-k)=0 := by
    apply sum_eq_zero; intro j hj
    have hj' := mem_range.mp hj
    rw [Nat.choose_eq_zero_of_lt (by omega : j<k)] <;> simp
  rw [he,mul_zero]
lemma B_diag (r : ℝ) (k : ℕ) : B r (k+1) (k+1)=(r-1)^(k+1) := by
  rw [B_succ]
  have he : ∑ j∈range (k+1),(j.choose k:ℝ)*r^(j-k)=1 := by
    rw [Finset.sum_eq_single k]
    · simp [Nat.choose_self]
    · intro j hj hne
      have hj' := mem_range.mp hj
      rw [Nat.choose_eq_zero_of_lt (by omega : j<k)]; simp
    · intro hk; exact False.elim (hk (mem_range.mpr (by omega)))
  rw [he,mul_one]
lemma B_first (r : ℝ) (n : ℕ) : B r n 1=r^n-1 := by
  rw [B_succ]
  simp only [zero_add,pow_one,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
  exact mul_geom_sum r n

-- The positive finite sum is the solution of the alternating prefix
-- recurrence. Pascal's identity proves the recurrence directly, without
-- manipulating a formal polynomial or an infinite generating function.
lemma B_recurrence (r : ℝ) {n k : ℕ} (hk : k≤n) :
    B r n (k+1)+B r n k=binomMass r n k := by
  cases k with
  | zero => rw [B_first,B_zero]; simp [binomMass]
  | succ k =>
    induction n,hk using Nat.le_induction with
    | base =>
      rw [B_outside r (by omega : k+1<k+2),B_diag]
      simp [binomMass,Nat.choose_self]
    | succ n hn ih =>
      rw [B_n_succ,B_n_succ]
      unfold binomMass at ih ⊢
      rw [Nat.choose_succ_succ,Nat.cast_add]
      have he : n-k = (n-(k+1))+1 := by omega
      have he' : n+1-(k+1)=n-k := by omega
      rw [he',he,pow_succ]
      simp only [Nat.succ_eq_add_one,pow_succ r]
      linear_combination ih

lemma B_pos {r : ℝ} (hr : 1<r) {n k : ℕ} (hk : k≤n) : 0<B r n k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [B_succ]
    refine mul_pos (pow_pos (sub_pos.mpr hr) _) ?_
    have hp : ∀ j∈range n,0≤(j.choose k:ℝ)*r^(j-k) := fun j _=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    have hsingle : (k.choose k:ℝ)*r^(k-k)≤∑ j∈range n,(j.choose k:ℝ)*r^(j-k) :=
      single_le_sum hp (mem_range.mpr (by omega))
    simp [Nat.choose_self] at hsingle
    linarith

-- Weights of the actual r-cubical lattice indexed by ranks 0,...,n+1.
def cubicalWeights (r : ℝ) (n : ℕ) : ℕ→ℝ
  | 0=>1
  | k+1=>binomMass r n k

lemma signed_prefix_B (r : ℝ) {n k : ℕ} (hk : k≤n) :
    pref (signed (cubicalWeights r n)) k=(-1:ℝ)^k*B r n k := by
  induction k with
  | zero => simp [pref,signed,cubicalWeights]
  | succ k ih =>
    have hrec := B_recurrence r (show k≤n by omega)
    unfold pref at *
    rw [sum_range_succ,ih (by omega)]
    unfold signed cubicalWeights
    rw [pow_succ]
    ring_nf
    rw [show binomMass r n k=B r n (k+1)+B r n k from hrec.symm]
    ring
lemma abs_prefix_B {r : ℝ} (hr : 1<r) {n k : ℕ} (hk : k≤n) :
    |pref (signed (cubicalWeights r n)) k|=B r n k := by
  rw [signed_prefix_B r hk,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (B_pos hr hk)]

end Readdy
