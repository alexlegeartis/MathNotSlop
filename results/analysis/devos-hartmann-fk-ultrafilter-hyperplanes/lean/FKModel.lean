import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms

namespace FKHyper
/-- The locally convex topology is on the presenting space, not necessarily
the relative product topology on raw sequences. -/
def HasFK (Y : Submodule ℂ (ℕ → ℂ)) : Prop :=
  ∃ (X : Type) (_inst0 : AddCommGroup X) (_inst1 : Module ℂ X) (_inst2 : Module ℝ X)
    (_inst3 : IsScalarTower ℝ ℂ X) (_inst4 : MetricSpace X) (_inst5 : IsUniformAddGroup X)
    (_inst6 : CompleteSpace X) (_inst7 : ContinuousSMul ℂ X)
    (_inst8 : LocallyConvexSpace ℝ X) (e : X ≃ₗ[ℂ] Y),
    ∀ i : ℕ, Continuous (fun x : X => (e x).val i)

def HasBK (Y : Submodule ℂ (ℕ → ℂ)) : Prop :=
  ∃ (X : Type) (_inst9 : NormedAddCommGroup X) (_inst10 : NormedSpace ℂ X)
    (_inst11 : CompleteSpace X) (e : X ≃ₗ[ℂ] Y),
    ∀ i : ℕ, Continuous (fun x : X => (e x).val i)

lemma HasBK.toFK {Y : Submodule ℂ (ℕ → ℂ)} (h : HasBK Y) : HasFK Y := by
  obtain ⟨X,ng,ns,hc,e,he⟩ := h
  letI : NormedAddCommGroup X := ng
  letI : NormedSpace ℂ X := ns
  letI : CompleteSpace X := hc
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  exact ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,e,he⟩

lemma bk_from_equiv {Y : Submodule ℂ (ℕ → ℂ)} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : X ≃ₗ[ℂ] Y) (he : ∀ i : ℕ, Continuous (fun x : X => (e x).val i)) :
    HasBK Y := ⟨X,inferInstance,inferInstance,inferInstance,e,he⟩
end FKHyper
