import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic
namespace HelsonAux
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
lemma spec_dual (U : Y →L[ℂ] Y) (D : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)
    (hd : ∀ f, D f = f.comp U) : spectrum ℂ D ⊆ spectrum ℂ U := by
  intro z hz
  by_contra h
  let A := algebraMap ℂ (Y →L[ℂ] Y) z - U
  have hu : IsUnit A := spectrum.notMem_iff.mp h
  let B : Y →L[ℂ] Y := ↑(hu.unit⁻¹)
  have h1 : B * A = 1 := hu.unit.inv_val
  have h2 : A * B = 1 := hu.unit.val_inv
  let P : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y := (ContinuousLinearMap.compL ℂ Y Y ℂ).flip B
  let Q : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y := z • (1 : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) - D
  have he (f : StrongDual ℂ Y) : Q f = f.comp A := by
    change z • f - D f = _
    rw [hd]
    apply ContinuousLinearMap.ext
    intro y
    change z • f y - f (U y) = f (z • y - U y)
    rw [map_sub,map_smul]
  apply spectrum.mem_iff.mp hz
  rw [Algebra.algebraMap_eq_smul_one]
  change IsUnit Q
  refine ⟨⟨Q,P,?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext
    intro f
    change Q (P f) = f
    rw [he]
    change f.comp (B * A) = f
    rw [h1]; rfl
  · apply ContinuousLinearMap.ext
    intro f
    change P (Q f) = f
    rw [he]
    change f.comp (A * B) = f
    rw [h2]; rfl

lemma spec_transfer (U : Y →L[ℂ] Y) (V : Z →L[ℂ] Z) (e : Y ≃L[ℂ] Z)
    (he : ∀ x, V (e x) = e (U x)) : spectrum ℂ V ⊆ spectrum ℂ U := by
  intro z hz
  by_contra h
  let A := algebraMap ℂ (Y →L[ℂ] Y) z - U
  let Q := algebraMap ℂ (Z →L[ℂ] Z) z - V
  have hu : IsUnit A := spectrum.notMem_iff.mp h
  let B : Y →L[ℂ] Y := ↑(hu.unit⁻¹)
  have h1 : B * A = 1 := hu.unit.inv_val
  have h2 : A * B = 1 := hu.unit.val_inv
  let P := e.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap)
  have hq (y : Y) : Q (e y) = e (A y) := by
    change z • e y - V (e y) = e (z • y - U y)
    rw [he,map_sub,map_smul]
  have hp (y : Y) : P (e y) = e (B y) := by
    change e (B (e.symm (e y))) = _
    rw [e.symm_apply_apply]
  apply spectrum.mem_iff.mp hz
  refine ⟨⟨Q,P,?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change Q (P (e y)) = e y
    rw [hp,hq]
    change e ((A * B) y) = _
    rw [h2]; rfl
  · apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change P (Q (e y)) = e y
    rw [hq,hp]
    change e ((B * A) y) = _
    rw [h1]; rfl
end HelsonAux
