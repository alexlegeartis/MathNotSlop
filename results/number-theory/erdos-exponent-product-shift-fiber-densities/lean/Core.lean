import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

open Finset Nat
open scoped BigOperators
namespace ErdosShift

def f (a : ℕ) : ℕ := max 1 a

def d0 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, f (n.factorization p)

theorem f_pos (a : ℕ) : 0 < f a := by
  unfold f
  omega

theorem d0_pos (n : ℕ) : 0 < d0 n := by
  unfold d0
  exact Finset.prod_pos fun _ _ => f_pos _

@[simp] theorem d0_one : d0 1 = 1 := by simp [d0]

theorem f_cube (a : ℕ) : f a ^ 3 ≤ 2 ^ (2 * a) := by
  induction a with
  | zero => norm_num [f]
  | succ a ih =>
    by_cases h : a < 3
    · interval_cases a <;> norm_num [f]
    · have h1 : 3 ≤ a := by omega
      have h2 : f a = a := max_eq_right (by omega)
      have h3 : f (a+1) = a+1 := max_eq_right (by omega)
      rw [h2] at ih
      rw [h3, show 2 * (a+1) = 2*a+2 by omega, pow_add]
      have h4 : (a+1)^3 ≤ 4*a^3 := by
        have hsq : 0 ≤ (a:ℤ)^2 * ((a:ℤ)-3) := mul_nonneg (sq_nonneg _) (by omega)
        have ha : 3 ≤ (a:ℤ) := by exact_mod_cast h1
        have : ((a:ℤ)+1)^3 ≤ 4*(a:ℤ)^3 := by
          nlinarith [sq_nonneg ((a:ℤ)-3), mul_nonneg (show 0 ≤ (a:ℤ)-3 by omega) (show 0 ≤ (a:ℤ) by positivity)]
        exact_mod_cast this
      exact h4.trans (by omega)

theorem d0_cube {n : ℕ} (hn : n ≠ 0) : d0 n ^ 3 ≤ n ^ 2 := by
  rw [d0, ← Finset.prod_pow]
  calc
    (∏ p ∈ n.primeFactors, f (n.factorization p) ^ 3) ≤
        ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p) := by
      apply Finset.prod_le_prod
      · intro p hp; positivity
      · intro p hp
        exact (f_cube _).trans (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)
    _ = n ^ 2 := by
      simp_rw [mul_comm 2, pow_mul]
      rw [Finset.prod_pow]; exact congrArg (· ^ 2) (Nat.prod_primeFactors_pow_factorization hn).symm

theorem d0_lt {n : ℕ} (hn : 1 < n) : d0 n < n := by
  have hc := d0_cube (n := n) (by omega)
  by_contra! h
  have := Nat.pow_le_pow_left h 3
  have hn2 : 0 < n^2 := by positivity
  have : n^2 < n^3 := by
    rw [show 3 = 2+1 by decide, pow_succ]
    nlinarith
  omega

theorem d0_squarefree {n : ℕ} (h : ∀ p ∈ n.primeFactors, n.factorization p ≤ 1) : d0 n = 1 := by
  unfold d0 f
  exact Finset.prod_eq_one fun p hp => max_eq_left (h p hp)

def shift (n : ℕ) := n + d0 n

def fibre (m : ℕ) : Finset ℕ := (range m).filter fun n => 0 < n ∧ shift n = m

theorem mem_fibre {m n : ℕ} : n ∈ fibre m ↔ n < m ∧ 0 < n ∧ shift n = m := by
  rw [fibre, Finset.mem_filter, Finset.mem_range]

def R (m : ℕ) := (fibre m).card

def isMatch (m k : ℕ) : Prop := 0 < k ∧ k < m ∧ d0 (m-k) = k

noncomputable def offsets (m K : ℕ) : Finset ℕ := by
  classical
  exact
    (range (K+1)).filter fun k => isMatch m k

theorem mem_offsets {m K k : ℕ} : k ∈ offsets m K ↔ k < K+1 ∧ isMatch m k := by
  classical
  rw [offsets, Finset.mem_filter, Finset.mem_range]
noncomputable def trunc (m K : ℕ) : ℕ := (offsets m K).card

theorem shift_lt (n : ℕ) : n < shift n := by
  unfold shift
  have := d0_pos n
  omega

theorem fibre_offsets (m : ℕ) : R m = trunc m m := by
  classical
  unfold R trunc
  apply Finset.card_bij (fun n _ => m-n)
  · intro n hn
    rw [mem_fibre] at hn
    simp only [mem_offsets, isMatch]
    have h : d0 n = m-n := by unfold shift at hn; omega
    exact ⟨by omega, by omega, by omega, by simpa [show m-(m-n)=n by omega] using h⟩
  · intro a ha b hb he
    rw [mem_fibre] at ha hb
    omega
  · intro k hk
    simp only [mem_offsets, isMatch] at hk
    refine ⟨m-k, ?_, by omega⟩
    rw [mem_fibre]
    unfold shift
    obtain ⟨_,hk1,hk2,hk3⟩ := hk
    exact ⟨by omega,by omega,by omega⟩

theorem trunc_mono (m : ℕ) {K L : ℕ} (h : K ≤ L) : trunc m K ≤ trunc m L := by
  classical
  unfold trunc
  apply Finset.card_le_card
  intro k hk
  simp only [mem_offsets] at hk ⊢
  exact ⟨by omega,hk.2⟩

theorem trunc_eq_of_no_late (m K : ℕ) (h : ∀ k > K, ¬ isMatch m k) :
    R m = trunc m K := by
  classical
  rw [fibre_offsets]
  unfold trunc
  congr 1
  ext k
  simp only [mem_offsets, isMatch] at *
  constructor
  · intro hk
    have hv : k ≤ K := by
      by_contra! hh
      exact h k hh hk.2
    exact ⟨by omega,hk.2⟩
  · intro hk
    exact ⟨by omega,hk.2⟩

end ErdosShift
