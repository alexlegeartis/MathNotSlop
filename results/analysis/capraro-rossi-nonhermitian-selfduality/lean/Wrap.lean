import Core
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
open Complex Function
open scoped ComplexConjugate
namespace Radius269
noncomputable section
structure Data269 where
  n : V → ℝ
  nn : ∀ x, 0 ≤ n x
  z : ∀ x, n x = 0 ↔ x = 0
  sm : ∀ (c : ℂ) x, n (c • x) = ‖c‖*n x
  add : ∀ x y, n (x+y) ≤ n x + n y
  pair : ∀ x y, ‖form x y‖ ≤ n x*n y
  att : ∀ x, ∃ y, n y ≤ 1 ∧ ‖form x y‖ = n x
def Wrap (d : Data269) := V
variable (d : Data269)
instance : AddCommGroup (Wrap d) := inferInstanceAs (AddCommGroup V)
instance : Module ℂ (Wrap d) := inferInstanceAs (Module ℂ V)
instance : Norm (Wrap d) := ⟨d.n⟩
def core269 : NormedSpace.Core ℂ (Wrap d) where
  norm_nonneg := d.nn
  norm_smul := d.sm
  norm_triangle := d.add
  norm_eq_zero_iff := d.z
instance : NormedAddCommGroup (Wrap d) := NormedAddCommGroup.ofCore (core269 d)
instance : NormedSpace ℂ (Wrap d) := NormedSpace.ofCore (core269 d)
instance : FiniteDimensional ℂ (Wrap d) := inferInstanceAs (FiniteDimensional ℂ V)
instance : CompleteSpace (Wrap d) := FiniteDimensional.complete ℂ (Wrap d)
def phi269 (x : Wrap d) : StrongDual ℂ (Wrap d) :=
  LinearMap.mkContinuous
    ({ toFun := fun y => form x y
       map_add' := fun y z => form_add2 x y z
       map_smul' := fun c y => form_smul2 c x y } : Wrap d →ₗ[ℂ] ℂ)
    (d.n x) (d.pair x)
lemma phi269_norm (x : Wrap d) : ‖phi269 d x‖ = ‖x‖ := by
  refine le_antisymm ((phi269 d x).opNorm_le_bound (norm_nonneg _) (d.pair x)) ?_
  obtain ⟨y,hy,e⟩ := d.att x
  change d.n x ≤ _
  rw [← e]
  exact ((phi269 d x).le_opNorm (show Wrap d from y)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hy)
lemma phi269_add (x y : Wrap d) : phi269 d (x+y) = phi269 d x + phi269 d y := by
  ext1 z
  exact form_add1 x y z
lemma phi269_smul (a : ℂ) (x : Wrap d) : phi269 d (a • x) = conj a • phi269 d x := by
  ext1 z
  exact form_smul1 a x z
lemma phi269_iso : Isometry (phi269 d) := by
  apply Isometry.of_dist_eq
  intro x y
  have h : phi269 d x - phi269 d y = phi269 d (x-y) := by
    rw [sub_eq_iff_eq_add,← phi269_add,sub_add_cancel]
  rw [dist_eq_norm,dist_eq_norm,h,phi269_norm]
lemma phi269_onto : Surjective (phi269 d) := by
  intro L
  let e : Wrap d := ((1,0) : V)
  let f : Wrap d := ((0,1) : V)
  let a := L e
  let b := L f
  let x : V := ((conj a+conj b)/2,(conj b-conj a)/2)
  refine ⟨x,?_⟩
  ext1 y
  let v : V := y
  have hy : y = v.1 • e + v.2 • f := by
    change v = v.1 • ((1,0) : V) + v.2 • ((0,1) : V)
    apply Prod.ext <;> simp
  change form x v = L y
  have ev : L y = v.1 * a + v.2 * b := by
    exact (congrArg L hy).trans (by rw [map_add,map_smul,map_smul]; rfl)
  rw [ev]
  have h2 : (starRingEnd ℂ) (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  simp [x,form,h2]
  <;> ring
end
end Radius269
