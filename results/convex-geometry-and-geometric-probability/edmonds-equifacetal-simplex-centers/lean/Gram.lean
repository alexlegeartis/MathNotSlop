import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped MatrixOrder
open Matrix
namespace Edmonds
theorem realize {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (h : M.PosSemidef) :
    ∃ v : ι → EuclideanSpace ℝ ι, ∀ i j, inner ℝ (v i) (v j) = M i j := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun k => B k i), ?_⟩
  intro i j
  rw [PiLp.inner_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [Real.inner_apply, mul_comm]
end Edmonds
