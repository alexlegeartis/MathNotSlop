import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators
namespace ErdosMultiplicity

theorem periodic_block_count (v : ℕ → ℕ) {T : ℕ}
    (hper : ∀ i, v (i+T) = v i) (q r : ℕ) :
    (∑ i ∈ Finset.range (q*T+r), v i) =
      q * (∑ i ∈ Finset.range T, v i) + ∑ i ∈ Finset.range r, v i := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hnum : (q+1)*T+r = T+(q*T+r) := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [hnum, Finset.sum_range_add]
    simp_rw [Nat.add_comm T, hper]
    rw [ih, Nat.add_mul, one_mul]
    omega

theorem periodic_count_window (v : ℕ → ℕ) {T : ℕ} (hT : 0 < T)
    (hper : ∀ i, v (i+T) = v i) (hb : ∀ i, v i ≤ 1) (N : ℕ) :
    let S := ∑ i ∈ Finset.range T, v i
    (N/T)*S ≤ ∑ i ∈ Finset.range N, v i ∧
      (∑ i ∈ Finset.range N, v i) ≤ (N/T)*S + T := by
  intro S
  have hn : (N/T)*T + N%T = N := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div N T
  have h := periodic_block_count v hper (N/T) (N%T)
  rw [hn] at h
  have hr' (r : ℕ) : (∑ i ∈ Finset.range r, v i) ≤ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hv := hb r
      omega
  have hr := hr' (N%T)
  have hm := Nat.mod_lt N hT
  dsimp [S]
  omega
#print axioms periodic_count_window
end ErdosMultiplicity
