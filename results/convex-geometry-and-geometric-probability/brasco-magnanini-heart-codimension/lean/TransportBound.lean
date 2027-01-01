import Wasserstein
namespace BM
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem costSet_symm (μ ν:Measure V) : costSet μ ν=costSet ν μ := by
  have swap_mem (μ ν:Measure V) (r:ℝ) (hr:r∈costSet μ ν): r∈costSet ν μ:=by
    obtain ⟨π,hπ,hi,hcost⟩:=hr
    refine ⟨Measure.map Prod.swap π,?_,?_,?_⟩
    · constructor
      · rw [Measure.map_map measurable_fst measurable_swap]
        exact hπ.2
      · rw [Measure.map_map measurable_snd measurable_swap]
        exact hπ.1
    · apply (integrable_map_measure (μ:=π)
        ((continuous_fst.dist continuous_snd : Continuous (costFn:V×V→ℝ)).aestronglyMeasurable)
        measurable_swap.aemeasurable).mpr
      have he:costFn ∘ Prod.swap=(costFn:V×V→ℝ):=by funext z; exact dist_comm z.2 z.1
      change Integrable (costFn ∘ Prod.swap) π
      rwa [he]
    · change r=∫ z:V×V,dist z.1 z.2∂Measure.map Prod.swap π
      rw [integral_map (μ:=π) measurable_swap.aemeasurable
        ((continuous_fst.dist continuous_snd : Continuous (costFn:V×V→ℝ)).aestronglyMeasurable),hcost]
      apply integral_congr_ae
      filter_upwards [] with x
      exact dist_comm _ _
  exact subset_antisymm (fun r hr=>swap_mem μ ν r hr) (fun r hr=>swap_mem ν μ r hr)

theorem W1_symm (μ ν:Measure V) : W1 μ ν=W1 ν μ:=congrArg sInf (costSet_symm μ ν)

theorem original_wasserstein_separation (μ:Measure V) [IsProbabilityMeasure μ] (hc:CompactCarrier μ) :
    ∃c:ℝ,0<c ∧ ∀A∈(Orth:Set (End V)),
      c*frobDist A (symGroup μ)≤W1 (Measure.map A μ) μ := by
  obtain ⟨c,hc',h⟩:=wasserstein_symmetry_separation μ hc
  exact ⟨c,hc',fun A hA=>by rw [W1_symm];exact h A hA⟩

/-- Construct the explicit finite-cost coupling. Inside the symmetric
cap use just the translation by -2a u; elsewhere use the linear
reflection. This is equivalent to first fixing the symmetric cap
while reflecting the remainder about the plane, then translating. -/
theorem vol_reflection_coupling (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (u:V) (a:ℝ) (hu:‖u‖=1) (hf:folds K u a) (hmean:(∫x in K,x∂volume)=0) :
    ∃π:Measure (V×V),Coupling ((volume:Measure V).restrict K)
      (Measure.map (R u) (volume.restrict K)) π ∧ Integrable costFn π ∧ ∫z,costFn z∂π≤4*(a*vol K) := by
  let S:=symCap K u a
  let D:=K\S
  let μ:Measure V:=volume.restrict K
  let μS:Measure V:=volume.restrict S
  let μD:Measure V:=volume.restrict D
  let F:V→V:=fun x=>x-(2*a)•u
  have hF:Continuous F:=continuous_id.sub continuous_const
  let πS:=graphLaw μS F
  let πD:=graphLaw μD (R u)
  let π:=πS+πD
  have ha:=admissible_nonneg K hK hi u a hu hf hmean
  have hSc:=symCap_compact K hK u a
  have hS:MeasurableSet S:=hSc.isClosed.measurableSet
  have hsub:S⊆K:=symCap_subset hf
  have hD:MeasurableSet D:=hK.isClosed.measurableSet.diff hS
  have hsplit:μS+μD=μ:=by
    have hh:=Measure.restrict_inter_add_sdiff (μ:=volume) K hS
    rwa [inter_eq_right.mpr hsub] at hh
  have hT:Measure.map (planeReflect u a) μS=μS:=by
    have hh:=((planeReflect_pres u a).restrict_image_emb (reflect_measEmbedding u a hu) S).map_eq
    rwa [symCap_invariant K u a hu] at hh
  have hRF : (R u:V→V)=F∘planeReflect u a:=by
    funext x; simp [F,planeReflect]
  have hRS:Measure.map (R u) μS=Measure.map F μS:=by
    rw [hRF,←Measure.map_map hF.measurable (planeReflect_cont u a).measurable,hT]
  have hcS:=graph_coupling μS F hF.measurable
  have hcD:=graph_coupling μD (R u) (R u).continuous.measurable
  have cpl:Coupling μ (Measure.map (R u) μ) π:=by
    constructor
    · change Measure.map Prod.fst (πS+πD)=μ
      rw [Measure.map_add _ _ measurable_fst,hcS.1,hcD.1,hsplit]
    · change Measure.map Prod.snd (πS+πD)=_
      rw [Measure.map_add _ _ measurable_snd,hcS.2,hcD.2,←hRS,←Measure.map_add _ _ (R u).continuous.measurable,hsplit]
  have hiS:Integrable (fun x=>dist x (F x)) μS:=
    (continuous_id.dist hF).continuousOn.integrableOn_compact hSc
  have hiD:Integrable (fun x=>dist x (R u x)) μD:=
    ((continuous_id.dist (R u).continuous).continuousOn.integrableOn_compact hK).mono_set sdiff_subset
  have hπS:Integrable costFn πS:=graph_integrable F hF.measurable hiS
  have hπD:Integrable costFn πD:=graph_integrable (R u) (R u).continuous.measurable hiD
  refine ⟨π,cpl,integrable_add_measure.mpr ⟨hπS,hπD⟩,?_⟩
  have hcostS: (∫z,costFn z∂πS)=∫x in S,2*a∂volume:=by
    rw [graph_cost μS F hF.measurable]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [dist_eq_norm]
    have hx:x-F x=(2*a)•u:=by simp [F]
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤2*a),hu,mul_one]
  have hcostD: (∫z,costFn z∂πD)≤∫x in D,2*(a-⟪u,x⟫)+2*a∂volume:=by
    rw [graph_cost μD (R u) (R u).continuous.measurable]
    have hcont:Continuous (fun x:V=>2*(a-⟪u,x⟫)+2*a):=by
      fun_prop
    apply setIntegral_mono_on hiD (hcont.continuousOn.integrableOn_compact hK |>.mono_set sdiff_subset) hD
    intro x hx
    have h₁:dist x (planeReflect u a x)=2*(a-⟪u,x⟫):=by
      rw [dist_eq_norm,norm_sub_rev,planeReflect_dist u x a hu,abs_of_nonneg (sub_nonneg.mpr (outside_below hx).le)]
    have h₂:dist (planeReflect u a x) (R u x)=2*a:=by
      rw [dist_eq_norm,planeReflect,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤2*a),hu,mul_one]
    exact (dist_triangle x (planeReflect u a x) (R u x)).trans_eq (by rw [h₁,h₂])
  have hg:IntegrableOn (fun x:V=>2*(a-⟪u,x⟫)) D volume:=
    (((continuous_const:Continuous (fun _:V=>(2:ℝ))).mul (gap_cont u a)).continuousOn.integrableOn_compact hK).mono_set sdiff_subset
  have hct:IntegrableOn (fun _:V=>2*a) K volume:=continuous_const.continuousOn.integrableOn_compact hK
  have hsum:(∫x in S,2*a∂volume)+(∫x in D,2*a∂volume)=2*a*vol K:=by
    rw [setIntegral_sdiff hS hct hsub]
    have he: (∫x in K,(2*a:ℝ)∂volume)=2*a*vol K:=by rw [setIntegral_const,vol,smul_eq_mul,mul_comm]
    linarith
  change (∫z,costFn z∂(πS+πD))≤_
  rw [integral_add_measure hπS hπD,hcostS]
  calc
    (∫x in S,(2*a:ℝ)∂volume)+(∫z,costFn z∂πD)
      ≤ (∫x in S,(2*a:ℝ)∂volume)+(∫x in D,2*(a-⟪u,x⟫)+2*a∂volume):=
        add_le_add le_rfl hcostD
    _ = _ := by
      have hg2:(∫x in D,2*(a-⟪u,x⟫)∂volume)=2*(a*vol K):=by
        change (∫x in K\symCap K u a,2*(a-⟪u,x⟫)∂volume)=_
        rw [integral_const_mul,gap_remainder K hK u a hu hf hmean]
      rw [integral_add hg (hct.mono_set sdiff_subset),hg2]
      linarith

def uniform (K:Set V) : Measure V := (volume K)⁻¹ • (volume:Measure V).restrict K

theorem uniform_prob (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty) :
    IsProbabilityMeasure (uniform K) := by
  refine ⟨?_⟩
  have hpos:0<(volume:Measure V) K:=(isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)
  unfold uniform
  rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hK.measure_lt_top.ne]

/-- The paper's upper bound for W1, for normalized volume and the true
minimal folding threshold. No Kantorovich duality result is required. -/
theorem uniform_reflection_W1 (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (hmean:(∫x in K,x∂volume)=0)
    (u:V) (hu:‖u‖=1) :
    W1 (Measure.map (R u) (uniform K)) (uniform K)≤4*threshold K u := by
  let a:=threshold K u
  have ha:folds K u a:=threshold_allowed K hK (hi.mono interior_subset) u hu
  obtain ⟨π,hπ,hπi,hπb⟩:=vol_reflection_coupling K hK hi u a hu ha hmean
  have hv:=volume_pos K hK hi
  let z:ℝ≥0∞:=(volume K)⁻¹
  have hz:z≠∞:=ENNReal.inv_ne_top.mpr (by
    intro h
    have hh:vol K=0:=by simp [vol,Measure.real,h]
    linarith)
  let γ:=z•π
  have hg:Coupling (uniform K) (Measure.map (R u) (uniform K)) γ:=by
    constructor
    · simp [γ,uniform,z,hπ.1]
    · simp [γ,uniform,z,hπ.2]
  have hgi:Integrable costFn γ:=hπi.smul_measure hz
  rw [W1_symm]
  apply (csInf_le (cost_bdd _ _) (show (∫z,costFn z∂γ)∈costSet _ _ from ⟨γ,hg,hgi,rfl⟩)).trans
  change (∫x,costFn x∂(z•π))≤4*threshold K u
  rw [integral_smul_measure,smul_eq_mul]
  have hreal:z.toReal=(vol K)⁻¹:=by simp [z,vol,Measure.real]
  rw [hreal]
  refine (mul_le_mul_of_nonneg_left hπb (inv_nonneg.mpr hv.le)).trans_eq ?_
  change (vol K)⁻¹*(4*(a*vol K))=4*a
  field_simp

end
end BM
