import GroupStep
import Determine
import Displacement
import Mathlib.Analysis.Convex.Topology
namespace BM
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem p_zero_iff_preserving {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) (A:End V) :
    p μ A=0↔Measure.map A μ=μ := by
  constructor
  · intro hp
    letI : IsFiniteMeasure (Measure.map A μ):=inferInstance
    apply determine
    intro f hf
    have h:=p_zero_tests hc A hp ⟨f,hf⟩
    rw [integral_map (μ:=μ) A.continuous.aemeasurable hf.continuous.aestronglyMeasurable]
    exact h
  · exact p_of_preserving hc A

def orthIso (A:End V) (hA:A∈Orth) : V ≃ₗᵢ[ℝ] V := by
  let l:V→ₗᵢ[ℝ] V := ⟨A.toLinearMap,hA⟩
  exact LinearIsometryEquiv.ofSurjective l (LinearMap.injective_iff_surjective.mp l.injective)

@[simp] theorem orthIso_apply (A:End V) (hA:A∈Orth) (x:V) : orthIso A hA x=A x:=rfl

def orthInv (A:End V) (hA:A∈Orth) : End V := (orthIso A hA).symm.toContinuousLinearMap

theorem orthInv_orth (A:End V) (hA:A∈Orth) : orthInv A hA ∈Orth:=
  fun x=>(orthIso A hA).symm.norm_map x

theorem orth_mul_inv (A:End V) (hA:A∈Orth) : A*orthInv A hA=1:=by
  ext x
  exact (orthIso A hA).apply_symm_apply x

theorem orth_inv_mul (A:End V) (hA:A∈Orth) : orthInv A hA*A=1:=by
  ext x
  exact (orthIso A hA).symm_apply_apply x

theorem orth_inner (A:End V) (hA:A∈Orth) (x y:V) :
    ⟪A x,A y⟫=⟪x,y⟫ := by
  simpa using (orthIso A hA).inner_map_map x y

theorem orth_inv_norm (A:End V) (hA:A∈Orth) : ‖A‖≤1 :=
  A.opNorm_le_bound (by norm_num) (fun x=>by rw [hA,one_mul])

theorem orth_closed : IsClosed (Orth:Set (End V)) := by
  have he:(Orth:Set (End V))=⋂x:V,{A|‖A x‖=‖x‖}:=by ext A; simp [Orth]
  rw [he]
  refine isClosed_iInter fun x=>isClosed_eq ?_ continuous_const
  exact ((ContinuousLinearMap.apply ℝ V x).continuous).norm

theorem orth_compact : IsCompact (Orth:Set (End V)) := by
  apply (isCompact_closedBall (0:End V) 1).of_isClosed_subset orth_closed
  intro A hA
  simpa only [mem_closedBall,dist_zero_right] using orth_inv_norm A hA

def symGroup (μ:Measure V) : Set (End V) := {A∈Orth|Measure.map A μ=μ}

theorem symGroup_zero {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) :
    symGroup μ={A∈Orth|p μ A=0}:=by
  ext A; exact and_congr_right (fun _=>(p_zero_iff_preserving hc A).symm)

theorem symGroup_mul {μ:Measure V} {A B:End V} (ha:A∈symGroup μ) (hb:B∈symGroup μ) :
    A*B∈symGroup μ := by
  refine ⟨orth_mul ha.1 hb.1,?_⟩
  change Measure.map (A∘B) μ=μ
  rw [←Measure.map_map A.continuous.measurable B.continuous.measurable,hb.2,ha.2]

theorem symGroup_inv {μ:Measure V} {A:End V} (hA:A∈symGroup μ):
    orthInv A hA.1∈symGroup μ := by
  refine ⟨orthInv_orth A hA.1,?_⟩
  let B:=orthInv A hA.1
  change Measure.map B μ=μ
  have he:B∘A=id:=funext fun x=>(orthIso A hA.1).symm_apply_apply x
  calc
    Measure.map B μ=Measure.map B (Measure.map A μ):=congrArg (Measure.map B) hA.2.symm
    _=Measure.map (B∘A) μ:=Measure.map_map B.continuous.measurable A.continuous.measurable
    _=μ:=by rw [he,Measure.map_id]

theorem p_inv_zero {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A:End V) (hA:A∈Orth) (hp:p μ A=0) :
    p μ (orthInv A hA)=0 := by
  have ha:A∈symGroup μ:=⟨hA,(p_zero_iff_preserving hc A).mp hp⟩
  exact (p_zero_iff_preserving hc _).mpr (symGroup_inv ha).2

/-- Quantitative separation from the compact orthogonal stabilizer.
The operator norm version is used below; all original measure
symmetries, not merely support symmetries, are included exactly. -/
theorem symmetry_bound {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) :
    ∃c:ℝ,0<c ∧ ∀A∈(Orth:Set (End V)), c*infDist A (symGroup μ)≤p μ A := by
  rw [symGroup_zero hc]
  apply NearIdentity.group_infDist_separation Orth orth_compact one_orth
    (fun a ha b hb=>orth_mul ha hb) orth_inv_norm (p μ) (p_cont hc) (p_one μ)
    (fun a _=>p_nonneg hc a) (fun a ha b hb=>p_mul_le hc a b ha)
  intro g hg hg0
  exact ⟨orthInv g hg,orthInv_orth g hg,p_inv_zero hc g hg hg0,orth_mul_inv g hg,orth_inv_mul g hg⟩

theorem support_volK (K:Set V) (hK:IsCompact K) (hconv:Convex ℝ K) (hi:(interior K).Nonempty) :
    ((volume:Measure V).restrict K).support=K := by
  apply subset_antisymm
  · exact (Measure.support_restrict_subset.trans inter_subset_left).trans
      (by rw [hK.isClosed.closure_eq])
  · have h:interior K⊆((volume:Measure V).restrict K).support:=by
      have hh:=Measure.interior_inter_support (μ:=(volume:Measure V)) (s:=K)
      rw [Measure.support_eq_univ,inter_univ] at hh
      exact hh
    have hc:=closure_minimal h (Measure.isClosed_support (μ:=(volume:Measure V).restrict K))
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hi,hK.isClosed.closure_eq] at hc
    exact hc

theorem orth_map_vol (A:End V) (hA:A∈Orth) (K:Set V) :
    Measure.map A ((volume:Measure V).restrict K)=volume.restrict (A '' K) :=
  ((orthIso A hA).measurePreserving.restrict_image_emb
    (orthIso A hA).toMeasurableEquiv.measurableEmbedding K).map_eq

theorem symGroup_body_iff {K:Set V} (hK:IsCompact K) (hconv:Convex ℝ K) (hi:(interior K).Nonempty)
    {A:End V} (hA:A∈Orth) :
    A∈symGroup ((volume:Measure V).restrict K)↔A '' K=K := by
  constructor
  · intro ha
    have himage:IsCompact (A '' K):=hK.image A.continuous
    have hconv':Convex ℝ (A '' K):=hconv.linear_image A.toLinearMap
    have hi':(interior (A '' K)).Nonempty:=by
      change (interior ((orthIso A hA).toHomeomorph '' K)).Nonempty
      rw [←(orthIso A hA).toHomeomorph.image_interior K]
      exact hi.image _
    have h:=ha.2
    rw [orth_map_vol A hA K] at h
    have hh:=congrArg Measure.support h
    rwa [support_volK (A '' K) himage hconv' hi',support_volK K hK hconv hi] at hh
  · intro he
    exact ⟨hA,(orth_map_vol A hA K).trans (congrArg (volume:Measure V).restrict he)⟩

end
end BM
