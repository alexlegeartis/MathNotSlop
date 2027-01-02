import Lift
import Ranges
import Sequence
import Sep
import Obstruction
import Pull
import CotypeMean
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.LpSpace.Basic
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology TopologicalSpace MeasureTheory
namespace Sofi

universe u

/-- The absolutely summing theorem for operators from ℓ¹ into real Hilbert space. -/
def GrothendieckInput : Prop :=
  ∀ (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G],
    ∀ U : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] G, AbsSumming U

/-- The sufficient direction of Sofi (2008), Theorem 2.3(c), for the
sequence of columns of a 1-summing operator from ℓ¹. -/
def BvInput : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ U : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] E, AbsSumming U →
      BvRangeSeq (fun i => U (lp.single 1 i 1))

/-- The uniform mean-square formulation of the cotype-two theorem for L¹. -/
def L1SignInput : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω), ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (g : Fin d → Lp ℝ 1 μ),
      ∑ i, ‖g i‖^2 ≤ C * ((∑ σ : Fin d → Bool,
        ‖∑ i, (if σ i then (1:ℝ) else -1) • g i‖^2) /
        (Fintype.card (Fin d → Bool) : ℝ))

/-- The ℓ² direct sum of finite-dimensional Banach spaces is reflexive. -/
def ReflexiveInput : Prop :=
  ∀ (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℝ (E n)] [∀ n, CompleteSpace (E n)]
    [∀ n, FiniteDimensional ℝ (E n)],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp E 2))

theorem dual_not_l1 (C : L1SignInput.{u}) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : (X →L[ℝ] ℝ) →L[ℝ] Lp ℝ 1 μ) (K : ℝ) (hK : 0 < K)
    (h : ∀ x, ‖x‖ ≤ K * ‖T x‖) : False := by
  obtain ⟨c,hc,hm⟩ := C Ω μ
  exact dual_not_signTwo (pullback T K hK h (signTwo_from_mean c hc hm))

theorem X_separable : SeparableSpace X := sep_lp Block (by norm_num)
theorem H_separable : SeparableSpace H := sep_lp HBlock (by norm_num)

theorem X_reflexive (R : ReflexiveInput) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  letI : ∀ n, FiniteDimensional ℝ (Block n) := fun _ => inferInstance
  exact R Block

theorem all_p_ranges (B : HilbertBallInput) (G : GrothendieckInput) (V : BvInput)
    {p : ℝ} (hp : 1 ≤ p) (x : ℕ → X) (hx : Summable (fun i => ‖x i‖ ^ p)) :
    RangeSeq x ∧ BvRangeSeq x := by
  letI : SeparableSpace H := H_separable
  obtain ⟨D,z,M,hM,hz,_,he⟩ := common_lift hp x hx
  refine ⟨range_of_lift B x D z hM hz he,?_⟩
  let U := sequenceOp z M hM.le hz
  have H := V X (D.comp U) ((G H U).post D)
  have heq : (fun i => (D.comp U) (lp.single 1 i 1)) = x := by
    funext i
    change D (sequenceOp z M hM.le hz (lp.single 1 i 1)) = x i
    rw [sequenceOp_single,he]
  rw [heq] at H
  exact H

/-- The same explicit real Banach space simultaneously satisfies the two
range conclusions for every finite real p≥1, has non-L¹-embeddable dual,
and is not isomorphic even to a subspace of a Hilbert space. -/
theorem sofi_answers (B : HilbertBallInput) (G : GrothendieckInput) (V : BvInput)
    (C : L1SignInput.{u}) (R : ReflexiveInput) :
    SeparableSpace X ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧
    (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      ∀ (T : X →L[ℝ] E) (K : ℝ), (∀ x, ‖x‖ ≤ K * ‖T x‖) → False) ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω),
      ∀ (T : (X →L[ℝ] ℝ) →L[ℝ] Lp ℝ 1 μ) (K : ℝ),
      0 < K → (∀ x, ‖x‖ ≤ K * ‖T x‖) → False) ∧
    (∀ (p : ℝ), 1 ≤ p → ∀ x : ℕ → X,
      Summable (fun i => ‖x i‖ ^ p) → RangeSeq x ∧ BvRangeSeq x) := by
  refine ⟨X_separable,X_reflexive R,?_,?_,?_⟩
  · intro E _ _ T K h
    exact X_not_hilbert T K h
  · intro Ω _ μ T K hK h
    exact dual_not_l1 C μ T K hK h
  · intro p hp x hx
    exact all_p_ranges B G V hp x hx

end Sofi
