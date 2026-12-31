import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

set_option linter.unusedSectionVars false
open Set Filter Topology Submodule
open scoped InnerProductSpace
namespace Wojcik

variable {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

noncomputable def essentialNorm (A : H →L[𝕜] E) : ℝ :=
  Metric.infDist A {K : H →L[𝕜] E | IsCompactOperator K}

def FullEssential (A : H →L[𝕜] E) : Prop :=
  ∀ K : H →L[𝕜] E, IsCompactOperator K → ‖A‖ ≤ ‖A-K‖

theorem compact_zero : IsCompactOperator (0 : H →L[𝕜] E) := by
  have hcoe : (⇑(0 : H →L[𝕜] E) : H→E)=0 := by funext x; simp
  rw [hcoe]
  exact isCompactOperator_zero

theorem essentialNorm_le_norm (A : H →L[𝕜] E) : essentialNorm A≤‖A‖ := by
  have hh := Metric.infDist_le_dist_of_mem (x:=A) (s:={K : H →L[𝕜] E | IsCompactOperator K})
    (y:=0) compact_zero
  simpa [essentialNorm,dist_eq_norm] using hh

theorem fullEssential_iff (A : H →L[𝕜] E) : FullEssential A ↔ essentialNorm A=‖A‖ := by
  constructor
  · intro h
    apply le_antisymm (essentialNorm_le_norm A)
    unfold essentialNorm
    apply (Metric.le_infDist ⟨0,compact_zero⟩).mpr
    intro K hK
    rw [dist_eq_norm]
    exact h K hK
  · intro h K hK
    have hh := Metric.infDist_le_dist_of_mem (x:=A) (s:={K : H →L[𝕜] E | IsCompactOperator K})
      (y:=K) hK
    change essentialNorm A≤dist A K at hh
    rwa [h,dist_eq_norm] at hh

theorem finite_projection_compact (A : H →L[𝕜] E) (M : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 M] : IsCompactOperator (A.comp M.starProjection) := by
  have hid : IsCompactOperator (id : M→M) := (isCompactOperator_id_iff_finiteDimensional (𝕜:=𝕜)).mpr inferInstance
  have hp : IsCompactOperator (M.orthogonalProjectionOnto : H→M) := by
    simpa only [Function.id_comp] using hid.comp_clm M.orthogonalProjectionOnto
  have hk := hp.clm_comp (A.comp M.subtypeL)
  exact hk

theorem orthogonal_restriction_norm (A : H →L[𝕜] E) (hA : FullEssential A)
    (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    ‖A.comp Mᗮ.subtypeL‖=‖A‖ := by
  let B := A.comp Mᗮ.subtypeL
  have hB : ‖B‖≤‖A‖ := by
    apply B.opNorm_le_bound (norm_nonneg A)
    intro x
    exact A.le_opNorm (x:H)
  have he : A.comp Mᗮ.starProjection=A-A.comp M.starProjection := by
    ext x
    simp [Submodule.starProjection_orthogonal_val,map_sub]
  have hEq : A.comp Mᗮ.starProjection=B.comp Mᗮ.orthogonalProjectionOnto := by
    ext x
    rfl
  have hLow : ‖A‖≤‖A.comp Mᗮ.starProjection‖ := by
    rw [he]
    exact hA _ (finite_projection_compact A M)
  have hComp : ‖A.comp Mᗮ.starProjection‖≤‖B‖ := by
    rw [hEq]
    exact (B.opNorm_comp_le _).trans
      (by have hh:=Mᗮ.orthogonalProjectionOnto_norm_le
          nlinarith [norm_nonneg B,norm_nonneg Mᗮ.orthogonalProjectionOnto])
  exact le_antisymm hB (hLow.trans hComp)

theorem exists_norming_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (A : V →L[𝕜] E) (hA : 0<‖A‖) (ε : ℝ) (hε : 0<ε) :
    ∃ x : V, ‖x‖=1 ∧ ‖A‖-ε<‖A x‖ := by
  by_contra h
  push_neg at h
  have hh : ‖A‖≤max 0 (‖A‖-ε) := ContinuousLinearMap.opNorm_le_of_unit_norm
    (le_max_left _ _) (fun x hx=> (h x hx).trans (le_max_right _ _))
  rw [le_max_iff] at hh
  exact hh.elim (fun h=>by linarith) (fun h=>by linarith)

theorem norming_in_orthogonal (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0)
    (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] (ε : ℝ) (hε : 0<ε) :
    ∃ x : H, x∈Mᗮ ∧ ‖x‖=1 ∧ ‖A‖-ε<‖A x‖ := by
  have hh := orthogonal_restriction_norm A hA M
  obtain ⟨x,hx,h⟩ := exists_norming_unit (A.comp Mᗮ.subtypeL) (by rwa [hh,norm_pos_iff]) ε hε
  refine ⟨x,x.property,hx,?_⟩
  rwa [hh] at h

theorem zero_fullEssential : FullEssential (0 : H →L[𝕜] E) := by
  intro K hK
  simpa using norm_nonneg K

end Wojcik

