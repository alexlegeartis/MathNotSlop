import Wrap
open Complex Function
open scoped ComplexConjugate
namespace Radius269
noncomputable section
variable (d : Data269)
theorem bridge269 (ψ : Wrap d → StrongDual ℂ (Wrap d))
    (iso : Isometry ψ) (onto : Surjective ψ)
    (sym : ∀ x y, ψ x y = conj (ψ y x)) :
    ∃ T : V ≃ₗ[ℂ] V, (∀ x, d.n (T x) = d.n x) ∧
      ∀ x y : V, form (T x) y = conj (form (T y) x) := by
  let e : Wrap d ≃ StrongDual ℂ (Wrap d) :=
    Equiv.ofBijective (phi269 d) ⟨(phi269_iso d).injective,phi269_onto d⟩
  let t := (Equiv.ofBijective ψ ⟨iso.injective,onto⟩).trans e.symm
  have eq (x : Wrap d) : phi269 d (t x) = ψ x := e.apply_symm_apply (ψ x)
  have add (x y : Wrap d) : t (x+y) = t x + t y := by
    apply (phi269_iso d).injective
    rw [eq,phi269_add,eq,eq]
    ext1 z
    change ψ (x+y) z = ψ x z + ψ y z
    rw [sym (x+y) z,sym x z,sym y z,map_add,map_add]
  have sm (c : ℂ) (x : Wrap d) : t (c • x) = c • t x := by
    apply (phi269_iso d).injective
    rw [eq,phi269_smul,eq]
    ext1 y
    change ψ (c • x) y = conj c * ψ x y
    rw [sym (c • x) y,sym x y,map_smul,smul_eq_mul,map_mul]
  let T : V ≃ₗ[ℂ] V := { toEquiv := t, map_add' := add, map_smul' := sm }
  refine ⟨T,?_,?_⟩
  · intro x
    have zero : ψ 0 = 0 := by
      ext1 y
      change ψ 0 y = 0
      rw [sym 0 y,map_zero,map_zero]
    change ‖t (show Wrap d from x)‖ = ‖(show Wrap d from x)‖
    rw [← phi269_norm d,eq,← dist_zero_right (ψ _),← zero,iso.dist_eq,dist_zero_right]
  · intro x y
    let x' : Wrap d := x
    let y' : Wrap d := y
    have Hx : phi269 d (t x') y' = ψ x' y' :=
      congrArg (fun L : StrongDual ℂ (Wrap d) => L y') (eq x')
    have Hy : phi269 d (t y') x' = ψ y' x' :=
      congrArg (fun L : StrongDual ℂ (Wrap d) => L x') (eq y')
    change phi269 d (t x') y' = conj (phi269 d (t y') x')
    exact Hx.trans ((sym x' y').trans (congrArg (starRingEnd ℂ) Hy.symm))
end
end Radius269
