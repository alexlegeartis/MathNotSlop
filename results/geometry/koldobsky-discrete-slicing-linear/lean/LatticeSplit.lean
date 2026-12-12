import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

namespace KoldobskySplit

section Generic
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def split (v : M →ₗ[R] R) (z : M) (hz : v z = 1) :
    M ≃ₗ[R] LinearMap.ker v × R where
  toFun x := (⟨x - (v x) • z, by simp [hz]⟩, v x)
  invFun y := y.1.val + y.2 • z
  left_inv x := sub_add_cancel _ _
  right_inv y := by
    rcases y with ⟨⟨x,hx⟩,t⟩
    change v x = 0 at hx
    apply Prod.ext
    · apply Subtype.ext
      change x + t • z - (v (x + t • z)) • z = x
      simp [hx, hz]
    · change v (x + t • z) = t
      simp [hx, hz]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - (v (x+y)) • z = (x - (v x) • z) + (y - (v y) • z)
      rw [map_add, add_smul]
      abel
    · exact map_add _ _ _
  map_smul' t x := by
    apply Prod.ext
    · apply Subtype.ext
      change t • x - (v (t • x)) • z = t • (x - (v x) • z)
      simp [smul_sub, smul_smul]
    · exact map_smul _ _ _

@[simp] theorem split_snd (v : M →ₗ[R] R) (z : M) (hz : v z = 1) (x : M) :
    (split v z hz x).2 = v x := rfl
end Generic

theorem kernel_rank (n : ℕ) (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) :
    Module.finrank ℤ (LinearMap.ker v) = n := by
  let b := (LinearMap.ker v).basisOfPid (Pi.basisFun ℤ (Fin (n+1)))
  letI : Module.Free ℤ (LinearMap.ker v) := Module.Free.of_basis b.2
  letI : Module.Finite ℤ (LinearMap.ker v) := Module.Finite.of_basis b.2
  have h := (split v z hz).finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at h
  omega

noncomputable def chart (n : ℕ) (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) :
    (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) × ℤ := by
  let b := (LinearMap.ker v).basisOfPid (Pi.basisFun ℤ (Fin (n+1)))
  letI : Module.Free ℤ (LinearMap.ker v) := Module.Free.of_basis b.2
  letI : Module.Finite ℤ (LinearMap.ker v) := Module.Finite.of_basis b.2
  let b' := Module.finBasisOfFinrankEq ℤ (LinearMap.ker v) (kernel_rank n v z hz)
  exact (split v z hz).trans (b'.equivFun.prodCongr (LinearEquiv.refl ℤ ℤ))

@[simp] theorem chart_snd (n : ℕ) (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) (x : Fin (n+1) → ℤ) :
    (chart n v z hz x).2 = v x := rfl

#print axioms chart_snd

end KoldobskySplit

