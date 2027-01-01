import ProjectionGap
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
namespace BM
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def heart (K:Set V) : Set V := {x|∀u:V,‖u‖=1→⟪u,x⟫≤threshold K u}

theorem threshold_le_support (K:Set V) (hK:IsCompact K) (hne:K.Nonempty)
    (u:V) (hu:‖u‖=1) (a:ℝ) (hb:∀x∈K,⟪u,x⟫≤a):threshold K u≤a:=by
  apply threshold_le K hK hne u hu a
  rintro y ⟨x,⟨hx,hx'⟩,rfl⟩
  rw [planeReflect_fixed hu (le_antisymm (hb x hx) hx')]
  exact hx

/-- The halfspace definition is the original heart (which also includes
the restriction to K). This also covers boundary, nonsmooth K. -/
theorem heart_subset_body (K:Set V) (hK:IsCompact K) (hne:K.Nonempty) (hconv:Convex ℝ K) :
    heart K⊆K := by
  intro x hx
  by_contra hno
  obtain ⟨v,hv,hmin⟩:=exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv x
  have hn:x-v≠0:=sub_ne_zero.mpr fun h=>hno (h ▸ hv)
  have hnpos:=norm_pos_iff.mpr hn
  let u:V:=‖x-v‖⁻¹•(x-v)
  have hu:‖u‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnpos),inv_mul_cancel₀ hnpos.ne']
  have hb (w:V) (hw:w∈K):⟪u,w⟫≤⟪u,v⟫:=by
    have hh:= (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hmin w hw
    have hh':⟪u,w-v⟫≤0:=by
      change ⟪‖x-v‖⁻¹•(x-v),w-v⟫≤0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hh
    rwa [inner_sub_right,sub_nonpos] at hh'
  have hg:0<⟪u,x-v⟫:=by
    change 0<⟪‖x-v‖⁻¹•(x-v),x-v⟫
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  rw [inner_sub_right,sub_pos] at hg
  exact (not_lt_of_ge ((hx u hu).trans (threshold_le_support K hK hne u hu _ hb))) hg

theorem centered_threshold_nonneg (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (hmean:(∫x in K,x∂volume)=0) (u:V) (hu:‖u‖=1) : 0≤threshold K u :=
  admissible_nonneg K hK hi u _ hu
    (threshold_allowed K hK (hi.mono interior_subset) u hu) hmean

theorem zero_mem_heart (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (hmean:(∫x in K,x∂volume)=0) : (0:V)∈heart K:=by
  intro u hu; rw [inner_zero_right]
  exact centered_threshold_nonneg K hK hi hmean u hu

theorem normal_threshold_le_zero {K:Set V} (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) {u:V} (hu:u∈normals ((volume:Measure V).restrict K)) :
    threshold K u≤0:=by
  apply threshold_le K hK (hi.mono interior_subset) u hu.1 0
  rintro y ⟨x,⟨hx,_⟩,rfl⟩
  have himg: R u '' K=K:=(symGroup_body_iff hK hconv hi (R_orth u)).mp hu.2
  have hh:R u x∈K:=himg ▸ mem_image_of_mem (R u) hx
  simpa [planeReflect] using hh

theorem heart_subset_L {K:Set V} (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) :
    heart K⊆(L ((volume:Measure V).restrict K):Set V) := by
  intro x hx
  let μ:Measure V:=volume.restrict K
  have hz(u:V)(hu:u∈normals μ):⟪u,x⟫=0:=by
    have h₁:⟪u,x⟫≤0:=(hx u hu.1).trans (normal_threshold_le_zero hK hconv hi hu)
    have hneg:=normal_neg hu
    have h₂:⟪-u,x⟫≤0:=(hx (-u) hneg.1).trans (normal_threshold_le_zero hK hconv hi hneg)
    rw [inner_neg_left] at h₂
    linarith
  change x∈(E μ)ᗮ
  rw [Submodule.mem_orthogonal']
  have hspan:E μ≤LinearMap.ker (innerSL ℝ x).toLinearMap:=by
    apply Submodule.span_le.mpr
    intro u hu
    change ⟪x,u⟫=0
    rw [real_inner_comm]
    exact hz u hu
  intro u hu
  exact hspan hu

theorem relative_threshold_bound (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (hmean:(∫x in K,x∂volume)=0) :
    ∃r:ℝ,0<r ∧ ∀ u:V,‖u‖=1→ r*‖(L ((volume:Measure V).restrict K)).starProjection u‖≤threshold K u := by
  let μ:Measure V:=volume.restrict K
  letI : IsFiniteMeasure μ:=⟨by simpa [μ] using hK.measure_lt_top⟩
  have hc:CompactCarrier μ:=restrict_carrier K hK
  obtain ⟨c,hcpos,hc'⟩:=symmetry_bound hc
  obtain ⟨b,hbpos,hb'⟩:=relative_dist_gap hc
  have hv:=volume_pos K hK hi
  refine ⟨c*b/(4*vol K),by positivity,?_⟩
  intro u hu
  have hr:=p_reflection_bound K hK hi u (threshold K u) hu
    (threshold_allowed K hK (hi.mono interior_subset) u hu) hmean
  have hh:(c*b)*‖(L μ).starProjection u‖≤ 4*(threshold K u*vol K):=by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb' u hu) hcpos.le).trans ((hc' _ (R_orth u)).trans hr)
  change c*b/(4*vol K)*‖(L μ).starProjection u‖≤threshold K u
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity:0<4*vol K)).mpr (by nlinarith [hh])

theorem centered_relative_ball (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (hmean:(∫x in K,x∂volume)=0) :
    ∃r:ℝ,0<r ∧∀x∈(L ((volume:Measure V).restrict K):Set V),‖x‖≤r→x∈heart K := by
  obtain ⟨r,hr,hbound⟩:=relative_threshold_bound K hK hi hmean
  let μ:Measure V:=volume.restrict K
  refine ⟨r,hr,?_⟩
  intro x hx hnorm u hu
  have he:⟪u,x⟫=⟪(L μ).starProjection u,x⟫:=by
    rw [Submodule.starProjection_orthogonal_val,inner_sub_left,hx _ ((E μ).starProjection_apply_mem u),sub_zero]
  rw [he]
  have hb:=abs_real_inner_le_norm ((L μ).starProjection u) x
  refine ((le_abs_self _).trans hb).trans ?_
  have hh:‖(L μ).starProjection u‖*‖x‖≤ r*‖(L μ).starProjection u‖:=by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  exact hh.trans (hbound u hu)

/-- A relative ball fills exactly the stated affine hull. -/
theorem affine_relative_ball {H:Set V} {M:V} {L:Submodule ℝ V} {r:ℝ}
    (hr:0<r) (hs:∀x∈H,x-M∈L)
    (hb:∀x∈L,‖x‖≤r→M+x∈H) :
    affineSpan ℝ H=AffineSubspace.mk' M L := by
  apply le_antisymm
  · apply affineSpan_le.mpr
    intro x hx
    exact AffineSubspace.mem_mk'.mpr (hs x hx)
  · intro x hx
    have hdiff:x-M∈L:=AffineSubspace.mem_mk'.mp hx
    have hM:M∈H:=by simpa using hb 0 L.zero_mem (by simpa using hr.le)
    have hMs:M∈affineSpan ℝ H:=subset_affineSpan ℝ H hM
    by_cases hz:x-M=0
    · rwa [sub_eq_zero.mp hz]
    · have hnorm:0<‖x-M‖:=norm_pos_iff.mpr hz
      let t:=r/‖x-M‖
      have ht:0<t:=div_pos hr hnorm
      have hY:M+t•(x-M)∈H:=by
        apply hb _ (L.smul_mem t hdiff)
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
        exact (div_mul_cancel₀ r hnorm.ne').le
      have hYs:M+t•(x-M)∈affineSpan ℝ H:=subset_affineSpan ℝ H hY
      have hh: t⁻¹ • ((M+t•(x-M))-ᵥ M) +ᵥ M ∈ affineSpan ℝ H :=
        (affineSpan ℝ H).smul_vsub_vadd_mem t⁻¹ hYs hMs hMs
      simpa only [vsub_eq_sub,vadd_eq_add,add_sub_cancel_left,inv_smul_smul₀ ht.ne',sub_add_cancel] using hh

theorem centered_heart (K:Set V) (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) (hmean:(∫x in K,x∂volume)=0) :
    (affineSpan ℝ (heart K)=AffineSubspace.mk' (0:V) (L ((volume:Measure V).restrict K))) ∧
    ∃r:ℝ,0<r ∧∀x∈(L ((volume:Measure V).restrict K):Set V),‖x‖≤r→x∈heart K := by
  obtain ⟨r,hr,hb⟩:=centered_relative_ball K hK hi hmean
  refine ⟨affine_relative_ball hr ?_ ?_,r,hr,hb⟩
  · intro x hx
    simpa using heart_subset_L hK hconv hi hx
  · intro x hx hn
    simpa using hb x hx hn

end
end BM
