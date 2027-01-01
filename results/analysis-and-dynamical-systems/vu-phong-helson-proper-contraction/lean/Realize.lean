import OrbitInterp
import Calc
open Filter Topology Set NormedSpace
open scoped Pointwise ComplexOrder
namespace Helson
noncomputable section
variable {E : Set ℂ} (g : ZSpace E) (I : Interp (orbitW g))
def realization : ShiftModel (Y:=I.Y) E where
  J := (suppSpace E).subtypeL.comp I.J
  inj := Subtype.val_injective.comp I.inj
  S n := liftIso I (shiftZ n) (orbitW_inv g n)
  zero := fun y => by apply I.inj; rw [liftIso_spec,shiftZ_zero]
  add := fun n m y => by apply I.inj; rw [liftIso_spec,liftIso_spec,liftIso_spec,shiftZ_add]
  equivariant := fun n y => by change (I.J (liftIso I (shiftZ n) (orbitW_inv g n) y)).val = shift n (I.J y).val; rw [liftIso_spec]; rfl
  supported := fun y => (I.J y).property
lemma realization_nonzero (hg : g≠0) : ∃ y : I.Y, y≠0 := by
  have hw : g ∈ orbitW g := subset_closedAbsConvexHull (show g∈orbitK g from Or.inr ⟨0,shiftZ_zero _⟩)
  obtain ⟨y,hy⟩ := I.contains hw
  refine ⟨y,?_⟩
  intro h; rw [h,map_zero] at hy; exact hg hy.symm
end
end Helson
