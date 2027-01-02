import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
namespace BLBoundary
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
theorem endpoints (x y : V) (a : ℝ) (h : y = a • x) :
    y ∈ Submodule.span ℝ ({x} : Set V) := by
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
theorem polygon (v : ℕ → V) (N : ℕ)
    (recEq : ∀ i, i + 2 < N → ∃ a b : ℝ, 0 < b ∧
      v (i+1) = a • v i + b • v (i+2)) :
    ∀ j, j < N → v j ∈ Submodule.span ℝ ({v 0, v 1} : Set V) := by
  let S := Submodule.span ℝ ({v 0, v 1} : Set V)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    match j with
    | 0 => exact Submodule.subset_span (by simp)
    | 1 => exact Submodule.subset_span (by simp)
    | i+2 =>
      obtain ⟨a,b,hb,e⟩ := recEq i hj
      have h : b • v (i+2) ∈ S := by
        have t : b • v (i+2) = v (i+1) - a • v i := by rw [e, add_sub_cancel_left]
        rw [t]
        exact S.sub_mem (ih (i+1) (by omega) (by omega))
          (S.smul_mem a (ih i (by omega) (by omega)))
      simpa only [inv_smul_smul₀ hb.ne'] using S.smul_mem b⁻¹ h
end BLBoundary
