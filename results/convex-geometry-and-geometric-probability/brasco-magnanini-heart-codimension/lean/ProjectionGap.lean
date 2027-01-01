import Symmetry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
namespace BM
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def normals (μ:Measure V) : Set V := {u|‖u‖=1 ∧ R u∈symGroup μ}
def E (μ:Measure V) : Submodule ℝ V := Submodule.span ℝ (normals μ)
abbrev L (μ:Measure V) : Submodule ℝ V := (E μ)ᗮ

theorem symGroup_one (μ:Measure V) : (1:End V)∈symGroup μ:=by
  refine ⟨one_orth,?_⟩
  exact Measure.map_id

theorem symGroup_closed {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) :
    IsClosed (symGroup μ) := by
  rw [symGroup_zero hc]
  exact orth_closed.inter (isClosed_eq (p_cont hc) continuous_const)

theorem R_neg (u:V) (hu:‖u‖=1) : R (-u)=R u:=by
  ext x
  rw [R_apply (-u) x (by simpa using hu),R_apply u x hu,inner_neg_left,smul_neg]
  simp [mul_neg,neg_smul]

theorem normal_neg {μ:Measure V} {u:V} (hu:u∈normals μ) : -u∈normals μ:=by
  refine ⟨by simpa using hu.1,?_⟩
  rw [R_neg u hu.1]
  exact hu.2

theorem R_conj {A:End V} (hA:A∈Orth) (u:V) (hu:‖u‖=1) :
    R (A u)=A * R u * orthInv A hA := by
  ext x
  change R (A u) x=A (R u (orthInv A hA x))
  rw [R_apply (A u) x (by rw [hA,hu]), R_apply u _ hu,map_sub,map_smul]
  have hi:A (orthInv A hA x)=x:=(orthIso A hA).apply_symm_apply x
  have he:⟪A u,x⟫=⟪u,orthInv A hA x⟫:=by
    have hh:=orth_inner A hA u (orthInv A hA x)
    rwa [hi] at hh
  rw [hi,he]

theorem sym_normal {μ:Measure V} {A:End V} (hA:A∈symGroup μ)
    {u:V} (hu:u∈normals μ) : A u∈normals μ:=by
  refine ⟨by rw [hA.1,hu.1],?_⟩
  rw [R_conj hA.1 u hu.1]
  exact symGroup_mul (symGroup_mul hA hu.2) (symGroup_inv hA)

theorem sym_pres_E {μ:Measure V} {A:End V} (hA:A∈symGroup μ)
    {x:V} (hx:x∈E μ) : A x∈E μ := by
  change x∈Submodule.span ℝ (normals μ) at hx
  induction hx using Submodule.span_induction with
  | mem u hu=>exact Submodule.subset_span (sym_normal hA hu)
  | zero=>rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy hx' hy'=>rw [map_add]; exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx'=>rw [map_smul]; exact Submodule.smul_mem _ _ hx'

theorem proj_norm_le (M:Submodule ℝ V) (x:V) :
    ‖M.starProjection x‖≤‖x‖:= (M.starProjection.le_opNorm x).trans
      (by simpa using mul_le_mul_of_nonneg_right M.starProjection_norm_le (norm_nonneg x))

theorem E_proj_inner (μ:Measure V) (u:V) :
    ⟪u,(E μ).starProjection u⟫=‖(E μ).starProjection u‖^2 := by
  have h:⟪u-(E μ).starProjection u,(E μ).starProjection u⟫=0:=
    (E μ).starProjection_inner_eq_zero u _ ((E μ).starProjection_apply_mem u)
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at h
  exact h

theorem large_projection_dist (μ:Measure V) (u:V) (hu:‖u‖=1)
    (hlarge:(1:ℝ)/2≤‖(E μ).starProjection u‖) :
    ‖(L μ).starProjection u‖≤ infDist (R u) (symGroup μ) := by
  apply (le_infDist ⟨1,symGroup_one μ⟩).mpr
  intro A hA
  rw [dist_eq_norm]
  let e:V:=(E μ).starProjection u
  let l:V:=(L μ).starProjection u
  have he:e∈E μ:=(E μ).starProjection_apply_mem u
  have hAe:A e∈E μ:=sym_pres_E hA he
  have hepos:0<‖e‖:=by change 0<‖(E μ).starProjection u‖; linarith
  have hp:(L μ).starProjection ((R u-A) e)=-(2*‖e‖^2)•l:=by
    change (L μ).starProjection (R u e-A e)=_
    rw [R_apply u e hu,map_sub,map_sub,map_smul,
      Submodule.starProjection_orthogonal_apply_eq_zero he,
      Submodule.starProjection_orthogonal_apply_eq_zero hAe,
      zero_sub,sub_zero,←neg_smul]
    have hi:⟪u,e⟫=‖e‖^2:=E_proj_inner μ u
    rw [hi]
  have hb:‖(L μ).starProjection ((R u-A) e)‖≤‖R u-A‖*‖e‖:=
    (proj_norm_le (L μ) _).trans ((R u-A).le_opNorm e)
  rw [hp,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity:0≤2*‖e‖^2)] at hb
  have heq:2*‖e‖^2*‖l‖=(2*‖e‖*‖l‖)*‖e‖:=by ring
  rw [heq] at hb
  have hb':2*‖e‖*‖l‖≤‖R u-A‖:=le_of_mul_le_mul_right hb hepos
  have hh:1≤2*‖e‖:=by change 1≤2*‖(E μ).starProjection u‖; linarith
  simpa only [one_mul,l] using ((mul_le_mul_of_nonneg_right hh (norm_nonneg l)).trans hb')

/-- Rank-one polynomial representation provides continuity on the unit sphere,
even though the reflection associated with the zero vector is different. -/
theorem R_poly (u:V) (hu:‖u‖=1) :
    R u=(1:End V)-(2:ℝ)•InnerProductSpace.rankOne ℝ u u:=by
  ext x
  rw [R_apply u x hu]
  simp [InnerProductSpace.rankOne_def,smul_smul]

theorem R_continuousOn : ContinuousOn (R:V→End V) (sphere 0 1) := by
  have hp:Continuous (fun u:V=>(1:End V)-(2:ℝ) • InnerProductSpace.rankOne ℝ u u):=by
    have hh:Continuous (fun u:V=>InnerProductSpace.rankOne ℝ u u):=
      (InnerProductSpace.rankOne ℝ : V→L[ℝ] (V→L[ℝ] End V)).continuous.clm_apply continuous_id
    exact continuous_const.sub ((continuous_const : Continuous (fun _ : V=>(2:ℝ))).smul hh)
  apply hp.continuousOn.congr
  intro u hu
  exact R_poly u (by simpa only [mem_sphere,dist_zero_right] using hu)

/-- Uniform lower bound on reflection distance, measured in the direction
orthogonal to the span of all mirror normals. -/
theorem relative_dist_gap {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) :
    ∃b:ℝ,0<b ∧∀u:V,‖u‖=1→ b*‖(L μ).starProjection u‖≤ infDist (R u) (symGroup μ) := by
  let S:Set V:=sphere 0 1 ∩ {u|‖(E μ).starProjection u‖≤1/2}
  have hS:IsCompact S:=(isCompact_sphere (0:V) 1).inter_right
    (isClosed_le (E μ).starProjection.continuous.norm continuous_const)
  let F:V→ℝ:=fun u=>infDist (R u) (symGroup μ)
  have hF:ContinuousOn F S:=(continuous_infDist_pt (symGroup μ)).comp_continuousOn
    (R_continuousOn.mono inter_subset_left)
  have hpos : ∀u∈S,0<F u := by
    intro u hu
    have hu1:‖u‖=1:=by simpa only [mem_sphere,dist_zero_right] using hu.1
    have hno:R u∉symGroup μ:=by
      intro h
      have he:u∈E μ:=Submodule.subset_span ⟨hu1,h⟩
      have hs':‖(E μ).starProjection u‖≤1/2:=hu.2
      rw [Submodule.starProjection_eq_self_iff.mpr he,hu1] at hs'
      norm_num at hs'
    exact ((symGroup_closed hc).notMem_iff_infDist_pos ⟨1,symGroup_one μ⟩).mp hno
  by_cases hn:S.Nonempty
  · obtain ⟨v,hv,hmin⟩:=hS.exists_isMinOn hn hF
    let b:=min 1 (F v)
    refine ⟨b,lt_min (by norm_num) (hpos v hv),?_⟩
    intro u hu
    by_cases hlarge:(1:ℝ)/2≤‖(E μ).starProjection u‖
    · have h:=large_projection_dist μ u hu hlarge
      exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans h
    · have hs:u∈S:=⟨by simpa only [mem_sphere,dist_zero_right] using hu,
                       (lt_of_not_ge hlarge).le⟩
      have hproj:‖(L μ).starProjection u‖≤1:=(proj_norm_le (L μ) u).trans (le_of_eq hu)
      have hb:0≤b:=(lt_min (by norm_num) (hpos v hv)).le
      calc
        b*‖(L μ).starProjection u‖≤b:=mul_le_of_le_one_right hb hproj
        _≤F v:=min_le_right _ _
        _≤F u:=hmin hs
  · refine ⟨1,by norm_num,?_⟩
    intro u hu
    have hl:(1:ℝ)/2≤‖(E μ).starProjection u‖:=by
      by_contra! h
      apply hn
      exact ⟨u,by simpa only [mem_sphere,dist_zero_right] using hu,h.le⟩
    simpa using large_projection_dist μ u hu hl

end
end BM
