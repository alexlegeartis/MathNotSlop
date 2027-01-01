import Base
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Fin
namespace ZB
open PowerSeries
variable {ι R : Type*} [Fintype ι] [CommSemiring R]
noncomputable def kernel (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun k => if d ≤ k ∧ 0 < k then 1 else 0

theorem kernel_coeff (d m : ℕ) (t : ℕ → R) :
    coeff m (kernel d * PowerSeries.mk t) =
      ∑ a : Fin m, if d ≤ a.val+1 then t (m-(a.val+1)) else 0 := by
  rw [kernel, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [coeff_mk, lt_self_iff_false, and_false, if_false, zero_mul, add_zero,
    Nat.zero_lt_succ, and_true, ite_mul, one_mul]
  exact (Fin.sum_univ_eq_sum_range
    (fun k => if d ≤ k+1 then t (m-(k+1)) else 0) m).symm

theorem transfer (z : ι → ℕ) (T : ι → ℕ → R) (v : R)
    (recT : ∀ i m, T i m = 1 + v * ∑ a : Fin m, ∑ j : ι,
      if Nat.dist (z i) (z j) ≤ a.val+1 then T j (m-(a.val+1)) else 0)
    (i : ι) :
    PowerSeries.mk (T i) = PowerSeries.mk (fun _ => (1:R)) +
      C v * ∑ j : ι, kernel (Nat.dist (z i) (z j)) * PowerSeries.mk (T j) := by
  apply PowerSeries.ext
  intro m
  rw [map_add, coeff_mk, coeff_mk, coeff_C_mul, map_sum, recT i m, Finset.sum_comm]
  simp only [kernel_coeff]
end ZB
