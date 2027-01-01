import Base
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace BMR
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma kernel_infinite (P : V →L[ℝ] E) (J₂ : E →L[ℝ] V)
    (hi : Function.Injective J₂) (hz : ∀ x, P (J₂ x) = 0)
    (he : ¬FiniteDimensional ℝ E) : ¬FiniteDimensional ℝ P.ker := by
  intro hf
  letI : FiniteDimensional ℝ P.ker := hf
  let L : E →L[ℝ] P.ker := J₂.codRestrict P.ker (fun x => hz x)
  apply he
  apply FiniteDimensional.of_injective L.toLinearMap
  intro x y h
  exact hi (congrArg (fun z : P.ker => (z : V)) h)
end BMR
