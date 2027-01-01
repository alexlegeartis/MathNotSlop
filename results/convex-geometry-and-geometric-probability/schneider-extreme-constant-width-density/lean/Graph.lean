import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
namespace CW
open scoped ContDiff
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq I]
noncomputable def graph (s : Finset I) (t : I → ℝ) (y : I → E) (x : ℝ) : E :=
  ∑ i ∈ s, (Lagrange.basis s t i).eval x • y i

theorem graph_node {s : Finset I} {t : I → ℝ} (y : I → E)
    (ht : Set.InjOn t s) {i : I} (hi : i ∈ s) : graph s t y (t i) = y i := by
  unfold graph
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [Lagrange.eval_basis_self ht hi, one_smul]
  · intro j _ hji
    rw [Lagrange.eval_basis_of_ne hji hi, zero_smul]

theorem graph_smooth (s : Finset I) (t : I → ℝ) (y : I → E) :
    ContDiff ℝ ∞ (graph s t y) := by
  unfold graph
  refine ContDiff.sum (f := fun i x => (Lagrange.basis s t i).eval x • y i) ?_
  intro i _
  have hp : ContDiff ℝ ∞ (fun x : ℝ => (Lagrange.basis s t i).eval x) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (Polynomial.contDiff_aeval (𝕜 := ℝ) (Lagrange.basis s t i) ∞)
  exact hp.smul contDiff_const

theorem graph_kernel (s : Finset I) (t : I → ℝ) (y : I → E)
    (L : E →ₗ[ℝ] ℝ) (hy : ∀ i ∈ s, L (y i) = 0) (x : ℝ) :
    L (graph s t y x) = 0 := by
  rw [graph, map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, hy i hi, smul_zero]
end CW
