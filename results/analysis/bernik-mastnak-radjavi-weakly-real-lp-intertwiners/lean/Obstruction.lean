import CoordsBase
import Mathlib.Tactic.Positivity
namespace BMR
noncomputable section
variable {U V E X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]

/-- The standard bounded-below formulation of isomorphic Banach embedding. -/
def Embeds (U E : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (T : U →L[ℝ] E) (C : ℝ), 0<C ∧ ∀ x, ‖x‖ ≤ C*‖T x‖

lemma embeds_trans (h1 : Embeds U V) (h2 : Embeds V E) : Embeds U E := by
  obtain ⟨A,C,hC,hA⟩ := h1
  obtain ⟨B,K,hK,hB⟩ := h2
  refine ⟨B.comp A,C*K,mul_pos hC hK,fun x => ?_⟩
  calc
    ‖x‖ ≤ C*‖A x‖ := hA x
    _ ≤ C*(K*‖B (A x)‖) := mul_le_mul_of_nonneg_left (hB (A x)) hC.le
    _ = (C*K)*‖(B.comp A) x‖ := by rw [ContinuousLinearMap.comp_apply,mul_assoc]

lemma embeds_leftInverse (T : U →L[ℝ] E) (S : E →L[ℝ] U)
    (h : Function.LeftInverse S T) : Embeds U E := by
  refine ⟨T,‖S‖+1,by positivity,fun x => ?_⟩
  calc
    ‖x‖ = ‖S (T x)‖ := by rw [h]
    _ ≤ ‖S‖*‖T x‖ := S.le_opNorm _
    _ ≤ (‖S‖+1)*‖T x‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

lemma embeds_equiv (e : U ≃L[ℝ] E) : Embeds U E :=
  embeds_leftInverse e.toContinuousLinearMap e.symm.toContinuousLinearMap e.left_inv

lemma no_iso_of_coords (C : RealCoords X V) (h : ¬ Embeds V E) :
    ¬Nonempty (X ≃L[ℝ] E) := by
  rintro ⟨e⟩
  apply h
  have H : Embeds V X := by
    let A : V →L[ℝ] X := C.coords.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ V V)
    let B : X →L[ℝ] V := (ContinuousLinearMap.fst ℝ V V).comp C.coords.toContinuousLinearMap
    exact embeds_leftInverse A B (by intro x; simp [A,B])
  exact embeds_trans H (embeds_equiv e)
end
end BMR
