import QuotientAction
import QuaternionGroup
import Separability

noncomputable section
namespace MaximalNorm

open Topology Set
open scoped Quaternion

variable {E Z B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B]

lemma continuous_evalOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) : Continuous (fun g : Op V => g x) := by
  apply Metric.continuous_iff.mpr
  intro g ε hε
  refine ⟨ε / (‖x‖+1), div_pos hε (by positivity), ?_⟩
  intro f hf
  rw [dist_eq_norm]
  rw [dist_eq_norm] at hf
  have h := (f-g).le_opNorm x
  change ‖f x - g x‖ ≤ ‖f-g‖ * ‖x‖ at h
  exact h.trans_lt (by nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖x‖+1)).mp hf, norm_nonneg (f-g)])

lemma isoSubgroup_closed (p : EqNorm E) : IsClosed (IsoSubgroup p : Set (Op E)ˣ) := by
  have he : (IsoSubgroup p : Set (Op E)ˣ) =
      ⋂ x : E, {g : (Op E)ˣ | p.val ((g:Op E) x) = p.val x} := by
    ext g
    rw [Set.mem_iInter]; rfl
  rw [he]
  apply isClosed_iInter
  intro x
  exact isClosed_eq ((eqNorm_continuous p).comp ((continuous_evalOp x).comp Units.continuous_val)) continuous_const

def isoPair (p : EqNorm E) : IsoSubgroup p → Op E × (Op E)ᵐᵒᵖ :=
  Units.embedProduct (Op E) ∘ Subtype.val

lemma isoPair_closed_embedding (p : EqNorm E) : IsClosedEmbedding (isoPair p) :=
  Units.isClosedEmbedding_embedProduct.comp (IsClosedEmbedding.subtypeVal (isoSubgroup_closed p))

lemma cx_isometry (d : ComparisonData E Z B) : Isometry d.cx := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,d.cx_norm]

lemma positive_powers_compact [CompleteSpace E] [CompleteSpace Z]
    (d : ComparisonData E Z B) (hFred : SSParametrix Z)
    (hBoundary : BoundaryFredholmLaw d) (hFR : FRSpectralLaw Z)
    (hNo : NoUnconditional (𝕜:=ℂ) (V:=Z))
    (hCircle : SpectrumCircleLaw Z) (hFS : FiniteSpectrumLaw (COp Z))
    (u : G E) :
    ∃ K : Set (Op E), IsCompact K ∧ ∀ n : ℕ, isoVal referenceNorm (u^n) ∈ K := by
  obtain ⟨D⟩ := actual_complex_decomposition d hFred hBoundary hFR hNo hCircle hFS u
  let W : Submodule ℂ (COp Z) := Submodule.span ℂ (D.proj '' (D.roots : Set ℂ))
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (D.roots.finite_toSet.image D.proj)
  let Kc : Set (COp Z) := Subtype.val '' Metric.closedBall (0:W) 1
  have hKc : IsCompact Kc := (isCompact_closedBall (0:W) 1).image continuous_subtype_val
  let K : Set (Op E) := d.cx ⁻¹' Kc
  have hK : IsCompact K := (cx_isometry d).isClosedEmbedding.isCompact_preimage hKc
  refine ⟨K,hK,?_⟩
  intro n
  change d.cx (isoVal referenceNorm (u^n)) ∈ Kc
  change complexVal d (u^n) ∈ Kc
  rw [map_pow]
  have hw : (complexVal d u)^n ∈ W := by
    rw [D.pow]
    apply Submodule.sum_mem
    intro a ha
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨a,ha,rfl⟩
  refine ⟨⟨(complexVal d u)^n,hw⟩,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]
  change ‖((complexRep d u:(COp Z)ˣ):COp Z)^n‖ ≤ 1
  simpa using complexRep_powers d u (n:ℤ)

lemma zpow_compact [CompleteSpace E] [CompleteSpace Z]
    (d : ComparisonData E Z B) (hFred : SSParametrix Z)
    (hBoundary : BoundaryFredholmLaw d) (hFR : FRSpectralLaw Z)
    (hNo : NoUnconditional (𝕜:=ℂ) (V:=Z))
    (hCircle : SpectrumCircleLaw Z) (hFS : FiniteSpectrumLaw (COp Z))
    (u : G E) :
    ∃ K : Set (Op E), IsCompact K ∧ ∀ n : ℤ, isoVal referenceNorm (u^n) ∈ K := by
  obtain ⟨K,hK,hp⟩ := positive_powers_compact d hFred hBoundary hFR hNo hCircle hFS u
  obtain ⟨L,hL,hn⟩ := positive_powers_compact d hFred hBoundary hFR hNo hCircle hFS u⁻¹
  refine ⟨K ∪ L,hK.union hL,?_⟩
  intro n
  cases n with
  | ofNat m => exact Or.inl (by simpa using hp m)
  | negSucc m =>
    apply Or.inr
    simpa [zpow_negSucc,inv_pow] using hn (m+1)

theorem isometry_cyclic_compact [CompleteSpace E] [CompleteSpace Z]
    (d : ComparisonData E Z B) (hFred : SSParametrix Z)
    (hBoundary : BoundaryFredholmLaw d) (hFR : FRSpectralLaw Z)
    (hNo : NoUnconditional (𝕜:=ℂ) (V:=Z))
    (hCircle : SpectrumCircleLaw Z) (hFS : FiniteSpectrumLaw (COp Z)) :
    cyclic_compact (G E) := by
  intro u
  obtain ⟨K,hK,hp⟩ := zpow_compact d hFred hBoundary hFR hNo hCircle hFS u
  let S := K ×ˢ (MulOpposite.op '' K)
  have hS : IsCompact S := hK.prod (hK.image MulOpposite.continuous_op)
  have hc : IsCompact (isoPair (referenceNorm : EqNorm E) ⁻¹' S) :=
    (isoPair_closed_embedding _).isCompact_preimage hS
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨n,rfl⟩
  change isoVal referenceNorm (u^n) ∈ K ∧ MulOpposite.op (isoVal referenceNorm ((u^n)⁻¹)) ∈ MulOpposite.op '' K
  refine ⟨hp n,⟨isoVal referenceNorm (u^(-n)), hp (-n),?_⟩⟩
  rw [zpow_neg]

end MaximalNorm

