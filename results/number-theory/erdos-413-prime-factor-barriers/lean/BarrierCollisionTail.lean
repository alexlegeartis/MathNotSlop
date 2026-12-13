import BarrierMertensWindow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
namespace OSP.Erdos413

theorem inverse_square_telescope (A M : ℕ) (hA : 0<A) :
    (∑ i ∈ Finset.range M, (1:ℝ)/(A+i+1:ℕ)^2) ≤ 1/(A:ℝ) - 1/(A+M:ℕ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hn : (0:ℝ)<(A+M:ℕ) := by exact_mod_cast (show 0<A+M by omega)
    have hstep : (1:ℝ)/((A+M:ℕ)+1)^2 ≤ 1/(A+M:ℕ) - 1/((A+M:ℕ)+1) := by
      have hp : (0:ℝ)<(A+M:ℕ)+1 := by positivity
      field_simp [hn.ne',hp.ne']
      nlinarith
    push_cast at *
    simp only [← add_assoc] at *
    linarith

#print axioms inverse_square_telescope
end OSP.Erdos413
