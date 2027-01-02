import NoHerm
import HermBridge
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.InnerProductSpace.Basic
namespace Radius269
open Complex Function
open scoped ComplexConjugate
noncomputable section
def data : Data269 := ⟨n,n_nn,n_zero_iff,n_smul,n_add,n_pair,n_att⟩
abbrev X := Wrap data
def identification : X → StrongDual ℂ X := phi269 data
lemma dim_X : Module.finrank ℂ X = 2 := by
  change Module.finrank ℂ (Prod ℂ ℂ) = 2
  rw [Module.finrank_prod,Module.finrank_self] <;> norm_num
def xAxis : X := ((1,0):V)
def yAxis : X := ((0,1):V)
lemma X_parallelogram :
  ‖xAxis+yAxis‖^2 + ‖xAxis-yAxis‖^2 ≠
    2*‖xAxis‖^2 + 2*‖yAxis‖^2 := parallelogram_fails
lemma X_notHilbert : ¬ Nonempty (InnerProductSpace ℂ X) := by
  rintro ⟨h⟩
  letI : InnerProductSpace ℂ X := h
  apply X_parallelogram
  have E := parallelogram_law_with_norm ℂ xAxis yAxis
  linarith
lemma X_accretive (x : X) (hx : x ≠ 0) : 0 < (identification x x).re := by
  let v : V := x
  change 0 < (form v v).re
  rw [form_re]
  exact sq_pos (show v ≠ 0 from hx)
lemma X_no_hermitian (ψ : X → StrongDual ℂ X) (hi : Isometry ψ) (ho : Surjective ψ)
    (hs : ∀ x y, ψ x y = conj (ψ y x)) : False := by
  obtain ⟨T,ht,hs'⟩ := bridge269 data ψ hi ho hs
  exact no_herm_T T ht hs'
theorem counterexample :
    Module.finrank ℂ X = 2 ∧ CompleteSpace X ∧
    ¬ Nonempty (InnerProductSpace ℂ X) ∧
    Isometry identification ∧ Surjective identification ∧
    (∀ x y, identification (x+y) = identification x + identification y) ∧
    (∀ c : ℂ, ∀ x, identification (c • x) = conj c • identification x) ∧
    (∀ x : X, x ≠ 0 → 0 < (identification x x).re) ∧
    (∃ x y : X, ‖x+y‖^2 + ‖x-y‖^2 ≠ 2*‖x‖^2 + 2*‖y‖^2) ∧
    (∀ ψ : X → StrongDual ℂ X, Isometry ψ → Surjective ψ →
      (∀ x y, ψ x y = conj (ψ y x)) → False) :=
  ⟨dim_X,inferInstance,X_notHilbert,phi269_iso data,phi269_onto data,phi269_add data,phi269_smul data,
    X_accretive,⟨xAxis,yAxis,X_parallelogram⟩,X_no_hermitian⟩
#print axioms Radius269.finite_certificate
#print axioms Radius269.asymmetry_sq
#print axioms Radius269.K_exists
#print axioms Radius269.polar_eq
#print axioms Radius269.n_pair
#print axioms Radius269.parallelogram_fails
#print axioms Radius269.no_herm_T
#print axioms Radius269.phi269_onto
#print axioms Radius269.bridge269
#print axioms Radius269.counterexample
end
end Radius269
