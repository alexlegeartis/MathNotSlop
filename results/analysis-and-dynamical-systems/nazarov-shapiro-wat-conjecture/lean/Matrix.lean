import Weak
import Mathlib.LinearAlgebra.Span.Defs
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace DiskEscape
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
lemma weak_of_matrix (v : ℕ → E)
    (hd : Dense (↑(Submodule.span ℂ (Set.range v)) : Set E))
    (T : ℕ → E →L[ℂ] E) {C : ℝ} (hb : ∀ n, ‖T n‖ ≤ C)
    (ht : ∀ i j, Tendsto (fun n => inner ℂ (T n (v i)) (v j)) atTop (𝓝 0))
    (x y : E) : Tendsto (fun n => inner ℂ (T n x) y) atTop (𝓝 0) := by
  refine weak_of_dense hd T hb ?_ x y
  intro u hu w hw
  change u ∈ Submodule.span ℂ (Set.range v) at hu
  change w ∈ Submodule.span ℂ (Set.range v) at hw
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨j,rfl⟩ := hw; exact ht i j
    | zero => simp
    | add a b _ _ ha hb' => simpa only [inner_add_right,add_zero] using ha.add hb'
    | smul a b _ h => simpa only [inner_smul_right,mul_zero] using h.const_mul a
  | zero => simp
  | add a b _ _ ha hb' => simpa only [map_add,inner_add_left,add_zero] using ha.add hb'
  | smul a b _ h => simpa only [map_smul,inner_smul_left,mul_zero] using h.const_mul (conj a)
end DiskEscape
