import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Tactic
open scoped InnerProductSpace
open Submodule
namespace Edmonds
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
theorem swapFix (x y : V) : ∃ e : V ≃ᵃⁱ[ℝ] V, e x = y ∧ ∀ z, dist z x = dist z y → e z = z := by
  let R := Submodule.reflection (ℝ ∙ (y-x))ᗮ
  let T := AffineIsometryEquiv.constVAdd ℝ V
  refine ⟨((T (-x)).trans R.toAffineIsometryEquiv).trans (T y),?_,?_⟩
  · change y + R (-x + x) = y
    simp
  intro z h
  change y + R (-x + z) = z
  rw [dist_eq_norm,dist_eq_norm] at h
  have a := Submodule.reflection_sub h
  rw [show z-x-(z-y) = y-x by abel] at a
  rw [add_comm (-x),←sub_eq_add_neg]
  change R (z-x) = z-y at a
  rw [a]; abel

theorem extendDistances {ι : Type*} [Fintype ι] (v w : ι → V)
    (h : ∀ i j, dist (w i) (w j) = dist (v i) (v j)) :
    ∃ e : V ≃ᵃⁱ[ℝ] V, ∀ i, e (v i) = w i := by
  classical
  suffices ∀ S : Finset ι, ∃ e : V ≃ᵃⁱ[ℝ] V, ∀ i ∈ S, e (v i) = w i by
    obtain ⟨e,he⟩ := this Finset.univ
    exact ⟨e,fun i => he i (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨AffineIsometryEquiv.refl ℝ V,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨r,ri,hr⟩ := swapFix (e (v i)) (w i)
    refine ⟨e.trans r,?_⟩
    intro j hj
    change r (e (v j)) = w j
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ri
    rw [he j hj]
    apply hr
    rw [h j i,←he j hj,e.isometry.dist_eq]
end Edmonds
