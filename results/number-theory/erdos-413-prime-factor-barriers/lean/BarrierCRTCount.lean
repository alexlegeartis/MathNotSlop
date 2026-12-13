import BarrierTruncTransfer
import Mathlib.Data.Nat.Choose.Bounds
open scoped BigOperators
namespace OSP.Erdos413

theorem bounded_residue_patterns {ι : Type*} (P : Finset ι) (m y r : ℕ)
    (hy : P.card ≤ y) (hm : 1 ≤ m*y) :
    (∑ T ∈ P.powerset, if T.card ≤ r then m ^ T.card else 0) ≤
      (r+1)*(m*y)^r := by
  classical
  rw [← Finset.sum_filter]
  have hsplit : (∑ T ∈ P.powerset with T.card ≤ r, m ^ T.card) =
      ∑ j ∈ Finset.range (r+1), (P.card.choose j) * m^j := by
    calc
      _ = ∑ j ∈ Finset.range (r+1), ∑ T ∈ P.powerset with T.card = j, m^j := by
        rw [Finset.sum_fiberwise_eq_sum_filter']
        simp only [Finset.mem_range, Nat.lt_succ_iff]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.powersetCard_eq_filter, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]; simp
  rw [hsplit]
  calc
    _ ≤ ∑ j ∈ Finset.range (r+1), (m*y)^r := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        P.card.choose j * m^j ≤ y^j*m^j :=
          Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hy _))
        _ = (m*y)^j := by rw [mul_pow,mul_comm (m^j)]
        _ ≤ (m*y)^r := Nat.pow_le_pow_right (by omega) hh
    _ = _ := by simp

#print axioms bounded_residue_patterns
end OSP.Erdos413
