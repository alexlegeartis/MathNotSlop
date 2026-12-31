import KernelSplit
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
namespace MaximalNorm

universe u v
open Topology Set

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

def ComplexIsometries (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] : Set (COp Y) :=
  {T | Function.Bijective T ∧ ∀ x, ‖T x‖=‖x‖}

def ComplexHI (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  ∀ U : Submodule ℂ Y, IsClosed (U : Set Y) →
    ∀ P : COp U, (∀ x, P (P x)=P x) →
      FiniteDimensional ℂ P.toLinearMap.range ∨ FiniteDimensional ℂ P.toLinearMap.ker

def ComplexReflexive (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  ∀ f : (Y →L[ℂ] ℂ) →L[ℂ] ℂ, ∃ y : Y, ∀ φ : Y →L[ℂ] ℂ, f φ = φ y

/-- FR Corollary 6.8 and compactness of the nearly trivial isometry action,
both for a separable reflexive complex HI Banach space without a basis. -/
def ComplexCompactLaw (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  ComplexHI Y → ComplexReflexive Y → TopologicalSpace.SeparableSpace Y →
    IsEmpty (SchauderBasis ℂ Y) → IsCompact (ComplexIsometries Y)

/-- Standard complex Banach norm induced from a real complex structure J,
with the supremum-of-rotations formula exactly as used in the paper. -/
structure RotationModel (J : Op V) where
  Y : Type u
  [addY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℂ Y]
  [completeY : CompleteSpace Y]
  e : V ≃L[ℝ] Y
  imag : ∀ x : V, e (J x) = Complex.I • e x
  norm_formula : ∀ x : V, ‖e x‖ = sSup {r : ℝ | ∃ t : ℝ,
      r = ‖Real.cos t • x + Real.sin t • J x‖}
attribute [instance] RotationModel.addY RotationModel.spaceY RotationModel.completeY

/-- Classical complex-structure construction on a real Banach space:
complex scalars act as aI+bJ and the rotation norm is equivalent. -/
def RotationConstructionLaw (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ J : Op V, (∀ x, J (J x) = -x) → Nonempty (RotationModel J)

/-- Standard restriction-of-scalars facts: a complex decomposition is a real
one, complementation/reflexivity/separability are unchanged, and a complex
Schauder basis realifies as consecutive pairs e_j,i e_j. -/
def ComplexInheritanceLaw (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  HI V → Reflexive V → TopologicalSpace.SeparableSpace V → NoBasis V →
    ∀ (J : Op V) (M : RotationModel J),
      ComplexHI M.Y ∧ ComplexReflexive M.Y ∧ TopologicalSpace.SeparableSpace M.Y ∧
      IsEmpty (SchauderBasis ℂ M.Y)

section Transfer
variable {J : Op V} (M : RotationModel J)

def realTransport (T : Op V) : Op M.Y :=
  M.e.toContinuousLinearMap.comp (T.comp M.e.symm.toContinuousLinearMap)

lemma realTransport_apply (T : Op V) (x : V) :
    realTransport M T (M.e x) = M.e (T x) := by
  simp [realTransport]

lemma realTransport_I (T : Op V) (hT : ∀ x, T (J x)=J (T x)) (y : M.Y) :
    realTransport M T (Complex.I • y) = Complex.I • realTransport M T y := by
  obtain ⟨x,rfl⟩ := M.e.surjective y
  rw [← M.imag x,realTransport_apply,realTransport_apply,hT,M.imag]

lemma realTransport_complex_smul (T : Op V) (hT : ∀ x, T (J x)=J (T x))
    (z : ℂ) (y : M.Y) : realTransport M T (z • y) = z • realTransport M T y := by
  have hz : z = (z.re:ℂ)+(z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rw [add_smul,add_smul,map_add,mul_smul,mul_smul]
  change realTransport M T (z.re • y) +
    realTransport M T (z.im • (Complex.I • y)) =
    z.re • realTransport M T y + z.im • (Complex.I • realTransport M T y)
  rw [map_smul,map_smul,realTransport_I M T hT]

def complexTransport (T : Op V) (hT : ∀ x, T (J x)=J (T x)) : COp M.Y where
  toLinearMap := {
    toFun := realTransport M T
    map_add' := map_add _
    map_smul' := realTransport_complex_smul M T hT }
  cont := (realTransport M T).continuous

lemma rotation_norm_preserved (T : Op V) (hT : ∀ x, T (J x)=J (T x))
    (hn : ∀ x, ‖T x‖=‖x‖) (x : V) :
    ‖M.e (T x)‖=‖M.e x‖ := by
  rw [M.norm_formula,M.norm_formula]
  have h : ∀ t : ℝ, ‖Real.cos t • T x + Real.sin t • J (T x)‖ =
      ‖Real.cos t • x + Real.sin t • J x‖ := by
    intro t
    rw [← hT,← map_smul,← map_smul,← map_add,hn]
  congr 1
  ext r; constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,ht.trans (h t)⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,ht.trans (h t).symm⟩

lemma complexTransport_mem (T : Op V) (hT : ∀ x, T (J x)=J (T x))
    (hb : Function.Bijective T) (hn : ∀ x, ‖T x‖=‖x‖) :
    complexTransport M T hT ∈ ComplexIsometries M.Y := by
  refine ⟨?_,?_⟩
  · exact M.e.bijective.comp (hb.comp M.e.symm.bijective)
  · intro y
    obtain ⟨x,rfl⟩ := M.e.surjective y
    change ‖realTransport M T (M.e x)‖=‖M.e x‖
    rw [realTransport_apply]
    exact rotation_norm_preserved M T hT hn x

def transportBack (S : COp M.Y) : Op V :=
  M.e.symm.toContinuousLinearMap.comp ((S.restrictScalars ℝ).comp M.e.toContinuousLinearMap)

lemma transportBack_continuous : Continuous (transportBack M) := by
  unfold transportBack
  have hc : Continuous (fun S : COp M.Y => S.restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ M.Y M.Y ℝ ℝ).continuous
  fun_prop

lemma transportBack_inverse (T : Op V) (hT : ∀ x, T (J x)=J (T x)) :
    transportBack M (complexTransport M T hT) = T := by
  ext x
  change M.e.symm (realTransport M T (M.e x)) = T x
  rw [realTransport_apply,M.e.symm_apply_apply]

theorem complex_commutant_contained_compact
    (hc : IsCompact (ComplexIsometries M.Y)) :
    ∃ K : Set (Op V), IsCompact K ∧
      ∀ T ∈ Isometries (referenceNorm : EqNorm V), (∀ x, T (J x)=J (T x)) → T ∈ K := by
  refine ⟨(transportBack M) '' ComplexIsometries M.Y,hc.image (transportBack_continuous M),?_⟩
  intro T hT h
  exact ⟨complexTransport M T h,complexTransport_mem M T h hT.1 hT.2,transportBack_inverse M T h⟩

end Transfer
end MaximalNorm

