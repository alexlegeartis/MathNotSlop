import CoordsBase
namespace BMR
open Complex
noncomputable section
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

def standardReal (C : RealCoords X V) : Submodule ℝ X :=
    ((ContinuousLinearMap.snd ℝ V V).comp C.coords.toContinuousLinearMap).ker
lemma standard_mem (C : RealCoords X V) (x : X) :
    x∈standardReal C ↔ (C.coords x).2=0 := Iff.rfl
lemma standard_real (C : RealCoords X V) : RealForm (standardReal C) := by
  refine ⟨ContinuousLinearMap.isClosed_ker _,?_,?_⟩
  · intro x hx hi
    rw [standard_mem] at hx hi
    rw [C.imul] at hi
    apply C.coords.injective
    simp only [map_zero]
    exact Prod.ext hi hx
  · intro x
    let u := C.coords.symm ((C.coords x).1,0)
    let v := C.coords.symm ((C.coords x).2,0)
    refine ⟨u,?_,v,?_,C.coords.injective ?_⟩
    · simp [standard_mem,u]
    · simp [standard_mem,v]
    · rw [map_add,C.imul]
      simp [u,v]
end
end BMR
