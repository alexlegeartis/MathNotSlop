import BarrierRatioFloor
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Semiring
namespace OSP.Erdos413

def omegaDistinct (n : ℕ) := n.primeFactors.card
def omegaWithMultiplicity (n : ℕ) := n.primeFactorsList.length

theorem distinct_le_multiplicity (n : ℕ) :
    omegaDistinct n ≤ omegaWithMultiplicity n := by
  rw [omegaDistinct,omegaWithMultiplicity,← Nat.toFinset_factors]
  exact List.toFinset_card_le _

def countWindowDivisors (P : Finset ℕ) (n j : ℕ) :=
  (P.filter (fun p => p∣n-j)).card

theorem window_divisors_le_omega (P : Finset ℕ) {n j : ℕ} (hj : j<n)
    (hp : ∀ p∈P,p.Prime) : countWindowDivisors P n j ≤ omegaDistinct (n-j) := by
  apply Finset.card_le_card
  intro p h
  obtain ⟨hP,hD⟩ := Finset.mem_filter.mp h
  exact (hp p hP).mem_primeFactors hD (Nat.sub_ne_zero_of_lt hj)

theorem mod_eq_iff_dvd_shift {n j p : ℕ} (hn : j≤n) (hp : j<p) :
    n%p=j ↔ p∣n-j := by
  rw [← Nat.modEq_iff_dvd' hn, Nat.ModEq, Nat.mod_eq_of_lt hp, eq_comm]

def actualBarrier (ε : ℝ) (f : ℕ → ℕ) (n : ℕ) :=
  ∀ j : ℕ, 1≤j → j<n → ε * (f (n-j):ℝ) ≤ j

theorem barrier_implies_relaxation {ε : ℝ} (hε : 0<ε) (P : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, omegaDistinct n≤f n) {n m : ℕ} (hm : m<n)
    (hp : ∀ p∈P,p.Prime) (hb : actualBarrier ε f n) :
    ∀ j : ℕ, 1≤j → j≤m → countWindowDivisors P n j ≤ ⌊(j:ℝ)/ε⌋₊ := by
  intro j hj hjm
  have H := hjm.trans_lt hm
  have h := (window_divisors_le_omega P H hp).trans (hf (n-j))
  have h' : (countWindowDivisors P n j:ℝ) ≤ (f (n-j):ℝ) := by exact_mod_cast h
  apply (Nat.le_floor_iff (by positivity)).mpr
  apply (le_div_iff₀ hε).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h' hε.le).trans (hb j hj H)

#print axioms barrier_implies_relaxation
end OSP.Erdos413
