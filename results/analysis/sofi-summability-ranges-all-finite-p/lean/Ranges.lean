import Base
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology TopologicalSpace MeasureTheory
namespace Sofi
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Range membership in the values of an actual norm-countably-additive vector measure. -/
def InRange (K : Set E) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω),
    letI := m
    ∃ ν : VectorMeasure Ω E, ∀ x ∈ K, ∃ A : Set Ω, MeasurableSet A ∧ ν A = x

def RangeSeq (x : ℕ → E) : Prop := InRange (Set.range x)

/-- A bounded-variation measure in an actual Banach superspace, with an isometric linear inclusion. -/
def BvRangeSeq (x : ℕ → E) : Prop :=
  ∃ (Z : Type) (nz : NormedAddCommGroup Z),
    letI := nz
    ∃ sz : NormedSpace ℝ Z,
      letI := sz
      ∃ cz : CompleteSpace Z,
        ∃ (J : E →ₗᵢ[ℝ] Z) (Ω : Type) (m : MeasurableSpace Ω),
          letI := m
          ∃ ν : VectorMeasure Ω Z,
            ν.variation Set.univ < ∞ ∧ ∀ i, ∃ A : Set Ω, MeasurableSet A ∧ ν A = J (x i)

theorem InRange.image {K : Set E} (h : InRange K) (D : E →L[ℝ] F) :
    InRange (D '' K) := by
  obtain ⟨Ω,m,ν,hν⟩ := h
  refine ⟨Ω,m,ν.mapRange D.toLinearMap.toAddMonoidHom D.continuous,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨A,hA,hEq⟩ := hν x hx
  exact ⟨A,hA,by change D (ν A) = D x; exact congrArg D hEq⟩

/-- Banach's Hilbert ball range theorem (Diestel–Uhl, Vector Measures, p.275).
Separable real Hilbert spaces are identified with a closed subspace of ℓ². -/
def HilbertBallInput : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E], InRange (Metric.closedBall (0:E) 1)

theorem range_of_lift {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [SeparableSpace G] (B : HilbertBallInput)
    (x : ℕ → E) (D : G →L[ℝ] E) (z : ℕ → G) {M : ℝ} (hM : 0 < M)
    (hz : ∀ i, ‖z i‖ ≤ M) (he : ∀ i, D (z i) = x i) : RangeSeq x := by
  have H := (B G).image (M • D)
  obtain ⟨Ω,m,ν,hν⟩ := H
  refine ⟨Ω,m,ν,?_⟩
  rintro _ ⟨i,rfl⟩
  apply hν
  refine ⟨M⁻¹ • z i,?_ ,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hM.le)]
    exact (inv_mul_le_one₀ hM).mpr (hz i)
  · change M • D (M⁻¹ • z i) = x i
    rw [map_smul,smul_smul,mul_inv_cancel₀ hM.ne',one_smul,he]

end Sofi
