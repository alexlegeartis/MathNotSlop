import HeartCentered
import Translate
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
namespace BM
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def shiftBody (K:Set V) (M:V) : Set V := (fun x=>x-M) '' K

theorem shift_compact (K:Set V) (M:V) (hK:IsCompact K) : IsCompact (shiftBody K M):=
  hK.image (continuous_id.sub continuous_const)

theorem shift_convex (K:Set V) (M:V) (hconv:Convex ℝ K) : Convex ℝ (shiftBody K M) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨a•x+b•y,hconv hx hy ha hb hab,?_⟩
  have hM:a•M+b•M=M:=by rw [←add_smul,hab,one_smul]
  change a•x+b•y-M=a•(x-M)+b•(y-M)
  simp only [smul_sub]
  calc
    a•x+b•y-M=a•x+b•y-(a•M+b•M):=by rw [hM]
    _ = _ := by abel

theorem shift_interior (K:Set V) (M:V) (hi:(interior K).Nonempty) :
    (interior (shiftBody K M)).Nonempty := by
  have he:shiftBody K M=(Homeomorph.addRight (-M)) '' K := by simp [shiftBody,sub_eq_add_neg]
  rw [he,←(Homeomorph.addRight (-M)).image_interior K]
  exact hi.image _

theorem centered_mean (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty) :
    (∫x in shiftBody K (center K),x∂volume)=0 := by
  have hv:=volume_pos K hK hi
  apply center_integral K hK (center K)
  change (∫x in K,x∂volume)=vol K • center K
  rw [center,smul_smul,mul_inv_cancel₀ hv.ne',one_smul]

theorem heart_shift_iff (K:Set V) (hK:IsCompact K) (hne:K.Nonempty) (M x:V) :
    x∈heart K↔x-M∈heart (shiftBody K M) := by
  constructor <;> intro hx u hu
  · have hh:=hx u hu
    rw [threshold_shift K hK hne M u hu] at hh
    rw [inner_sub_right]
    change ⟪u,x⟫-⟪u,M⟫≤threshold (shiftBody K M) u
    exact sub_le_iff_le_add.mpr hh
  · rw [threshold_shift K hK hne M u hu]
    have hh:=hx u hu
    rw [inner_sub_right] at hh
    exact sub_le_iff_le_add.mp hh

theorem sym_plane_centered (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (hmean:(∫x in K,x∂volume)=0) (u:V) (a:ℝ)
    (hu:‖u‖=1) (hs:planeReflect u a '' K=K) : a=0 := by
  have h:=(planeReflect_pres u a).setIntegral_image_emb (reflect_measEmbedding u a hu) (fun x:V=>a-⟪u,x⟫) K
  rw [hs] at h
  simp only [planeReflect_coord u _ a hu] at h
  have he:(fun x:V=>a-(2*a-⟪u,x⟫))=fun x=>-(a-⟪u,x⟫):=by funext x; ring
  rw [he,integral_neg,integral_gap_K K hK u a hmean] at h
  have hz:a*vol K=0:=by linarith
  exact (mul_eq_zero.mp hz).resolve_right (volume_pos K hK hi).ne'

theorem plane_image_shift (K:Set V) (M u:V) (a:ℝ) (hu:‖u‖=1) :
    planeReflect u (a-⟪u,M⟫) '' shiftBody K M=shiftBody (planeReflect u a '' K) M := by
  unfold shiftBody
  rw [image_image,image_image]
  congr 1
  funext x
  exact plane_shift M u x a hu

def mirrorNormals (K:Set V) : Set V :=
  {u|‖u‖=1 ∧ ∃a:ℝ,planeReflect u a '' K=K}
def mirrorSpan (K:Set V) : Submodule ℝ V := Submodule.span ℝ (mirrorNormals K)

/-- Every symmetry plane of the original body passes through its
centroid, and centering preserves exactly its unit mirror normals. -/
theorem mirror_plane_center (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (u:V) (a:ℝ) (hu:‖u‖=1) (ha:planeReflect u a '' K=K) :
    a=⟪u,center K⟫ := by
  have h:=plane_image_shift K (center K) u a hu
  rw [ha] at h
  have he:=sym_plane_centered (shiftBody K (center K)) (shift_compact K _ hK) (shift_interior K _ hi)
    (centered_mean K hK hi) u (a-⟪u,center K⟫) hu h
  exact sub_eq_zero.mp he

theorem mirror_normals_eq (K:Set V) (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) :
    mirrorNormals K=normals ((volume:Measure V).restrict (shiftBody K (center K))) := by
  ext u; constructor
  · rintro ⟨hu,a,ha⟩
    refine ⟨hu,(symGroup_body_iff (shift_compact K _ hK) (shift_convex K _ hconv)
      (shift_interior K _ hi) (R_orth u)).mpr ?_⟩
    have hh:=plane_image_shift K (center K) u a hu
    rw [ha,mirror_plane_center K hK hi u a hu ha,sub_self] at hh
    have he:planeReflect u 0=(R u : V→V):=by funext x; simp [planeReflect]
    rwa [he] at hh
  · intro hn
    refine ⟨hn.1,⟪u,center K⟫,?_⟩
    have hh: R u '' shiftBody K (center K)=shiftBody K (center K):=
      (symGroup_body_iff (shift_compact K _ hK) (shift_convex K _ hconv)
        (shift_interior K _ hi) (R_orth u)).mp hn.2
    have h:=plane_image_shift K (center K) u ⟪u,center K⟫ hn.1
    have he:planeReflect u 0=(R u:V→V):=by funext x; simp [planeReflect]
    rw [sub_self,he] at h
    rw [hh] at h
    have hinj:Function.Injective (fun x:V=>x-center K):=by
      intro x y he
      simpa using congrArg (fun z:V=>z+center K) he
    exact Set.image_injective.mpr hinj h.symm

theorem mirrorSpan_eq (K:Set V) (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) :
    mirrorSpan K = E ((volume:Measure V).restrict (shiftBody K (center K))) := by
  unfold mirrorSpan E
  rw [mirror_normals_eq K hK hconv hi]

/-- Every convex body, with its actual centroid and the actual
span of normals of all affine mirror-symmetry hyperplanes. -/
theorem heart_affine_hull (K:Set V) (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) :
    affineSpan ℝ (heart K)=AffineSubspace.mk' (center K) (mirrorSpan K)ᗮ ∧
    ∃r:ℝ,0<r ∧∀x∈(mirrorSpan K)ᗮ,‖x‖≤r→center K+x∈heart K := by
  let M:=center K
  let K':=shiftBody K M
  have hK':IsCompact K':=shift_compact K M hK
  have hc':Convex ℝ K':=shift_convex K M hconv
  have hi':(interior K').Nonempty:=shift_interior K M hi
  have hm':(∫x in K',x∂volume)=0:=centered_mean K hK hi
  have he:(mirrorSpan K)ᗮ=L ((volume:Measure V).restrict K'):=congrArg Submodule.orthogonal (mirrorSpan_eq K hK hconv hi)
  obtain ⟨r,hr,hb⟩:=centered_relative_ball K' hK' hi' hm'
  have hs : ∀x∈heart K,x-M∈(mirrorSpan K)ᗮ := by
    intro x hx
    rw [he]
    exact heart_subset_L hK' hc' hi' ((heart_shift_iff K hK (hi.mono interior_subset) M x).mp hx)
  have hbs : ∀x∈(mirrorSpan K)ᗮ,‖x‖≤r→M+x∈heart K := by
    intro x hx hn
    apply (heart_shift_iff K hK (hi.mono interior_subset) M (M+x)).mpr
    rw [add_sub_cancel_left,he] at *
    exact hb x hx hn
  exact ⟨affine_relative_ball hr hs hbs,r,hr,hbs⟩

theorem heart_codimension (K:Set V) (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) :
    Module.finrank ℝ V-Module.finrank ℝ (affineSpan ℝ (heart K)).direction =
      Module.finrank ℝ (mirrorSpan K) := by
  rw [(heart_affine_hull K hK hconv hi).1,AffineSubspace.direction_mk']
  have hh:=(mirrorSpan K).finrank_add_finrank_orthogonal
  omega

theorem symmetry_folding_eq (K:Set V) (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) (u:V) (hu:u∈mirrorNormals K) :
    threshold K u=⟪u,center K⟫ := by
  have hn:u∈normals ((volume:Measure V).restrict (shiftBody K (center K))):=
    (mirror_normals_eq K hK hconv hi) ▸ hu
  rw [threshold_shift K hK (hi.mono interior_subset) (center K) u hu.1]
  have h₁:=normal_threshold_le_zero (shift_compact K _ hK) (shift_convex K _ hconv) (shift_interior K _ hi) hn
  have h₂:=centered_threshold_nonneg _ (shift_compact K _ hK) (shift_interior K _ hi) (centered_mean K hK hi) u hu.1
  change threshold (shiftBody K (center K)) u+⟪u,center K⟫=⟪u,center K⟫
  linarith

/-- Literal independent directions formulation in Remark 2.5. -/
theorem brasco_magnanini_remark2_5 (K:Set V) (hK:IsCompact K) (hconv:Convex ℝ K)
    (hi:(interior K).Nonempty) :
    ∃f:Fin (Module.finrank ℝ V-Module.finrank ℝ (affineSpan ℝ (heart K)).direction)→V,
      LinearIndependent ℝ f ∧∀i, f i∈mirrorNormals K ∧ threshold K (f i)=⟪f i,center K⟫ := by
  rw [heart_codimension K hK hconv hi]
  obtain ⟨f,hf,_,hl⟩:=Submodule.exists_fun_fin_finrank_span_eq ℝ (mirrorNormals K)
  exact ⟨f,hl,fun i=>⟨hf i,symmetry_folding_eq K hK hconv hi _ (hf i)⟩⟩

end
end BM
