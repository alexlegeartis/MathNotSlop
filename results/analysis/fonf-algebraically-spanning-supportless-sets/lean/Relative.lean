import TopologyCardinal
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
open Set Filter Function Submodule Metric Bornology TopologicalSpace
open scoped Pointwise Topology
namespace Fonf
noncomputable section

def Attaining (M : Submodule ℝ H2) (W : Set M) : Prop :=
  ∃ f : M→ₗ[ℝ]ℝ,f≠0 ∧ ContinuousOn f W ∧ ∃ x∈W,∀ y∈W,f y≤f x

def ContinuouslyAttaining (M : Submodule ℝ H2) (W : Set M) : Prop :=
  ∃ f : M→L[ℝ]ℝ,f≠0 ∧ ∃ x∈W,∀ y∈W,f y≤f x

theorem affine_full_iff_difference_span (M : Submodule ℝ H2) {W : Set M} (hW : W.Nonempty) :
    affineSpan ℝ W=⊤ ↔ span ℝ (W-W)=⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ M M hW,vectorSpan_def]
  rfl

theorem proper_affine_attains (M : Submodule ℝ H2) {W : Set M} (hW : W.Nonempty)
    (hspan : span ℝ (W-W)≠⊤) : Attaining M W := by
  obtain ⟨f,hf,hker⟩:=Submodule.exists_le_ker_of_lt_top (span ℝ (W-W)) (lt_top_iff_ne_top.mpr hspan)
  obtain ⟨w,hw⟩:=hW
  have he (z : M) (hz : z∈W) : f z=f w := by
    have hh : z-w∈LinearMap.ker f := hker (subset_span ⟨z,hz,w,hw,rfl⟩)
    exact sub_eq_zero.mp (by simpa using hh)
  exact ⟨f,hf,continuousOn_const.congr he,w,hw,fun z hz=>(he z hz).le⟩

theorem ambient_span_contains (M : Submodule ℝ H2) {W : Set M} {C : Set H2}
    (hWC : (fun x : M=> (x:H2)) '' W⊆C) (hspan : span ℝ (W-W)=⊤) :
    M≤span ℝ (C-C) := by
  intro x hx
  let z : M := ⟨x,hx⟩
  have hz : z∈span ℝ (W-W) := by rw [hspan]; trivial
  have hmap (z : M) (hz : z∈span ℝ (W-W)) : (z:H2)∈span ℝ (C-C) := by
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,ha,b,hb,rfl⟩:=hv
      exact subset_span ⟨a,hWC ⟨a,ha,rfl⟩,b,hWC ⟨b,hb,rfl⟩,rfl⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul a b _ hb => exact Submodule.smul_mem _ a hb
  exact hmap z hz

theorem restrict_max (M : Submodule ℝ H2) (hdense : Dense (M:Set H2))
    (W : Set M) (x : M) (hx : x∈W) (g : H2→L[ℝ]ℝ) (hg : g≠0)
    (h : ∀ y∈W,g y≤g x) : ContinuouslyAttaining M W := by
  refine ⟨g.comp M.subtypeL,?_ ,x,hx,h⟩
  intro hz
  apply hg
  ext y
  have hsub : (M : Set H2) ⊆ {z : H2 | g z = 0} := by
    intro z hzm
    exact DFunLike.congr_fun hz (⟨z,hzm⟩ : M)
  exact closure_minimal hsub (isClosed_eq g.continuous continuous_const) (hdense y)

-- A nonzero continuous functional on actual ℓ²; coordinate 0 of e₀ is 1.
theorem nonzero_continuous : ∃ g : H2→L[ℝ]ℝ,g≠0 := by
  let g : H2→L[ℝ]ℝ := lp.evalCLM ℝ (fun _ : ℕ=>ℝ) 2 0
  refine ⟨g,?_⟩
  intro h
  have he := DFunLike.congr_fun h (coordVector 0)
  change (coordVector 0) 0=(0:ℝ) at he
  simp [coordVector,lp.single_apply] at he

theorem full_affine_attains (prior : WeakCompactnessInput H2) (l : H2→ₗ[ℝ]ℝ)
    (hdense : Dense (LinearMap.ker l : Set H2))
    (hselect : ∀ C : Set H2,C.Nonempty→IsClosed C→IsBounded C→Convex ℝ C→
      span ℝ (C-C)=⊤→∃ x∈supportSet C,x∈LinearMap.ker l)
    (W : Set (LinearMap.ker l)) (hne : W.Nonempty) (hclosed : IsClosed W)
    (hbound : IsBounded W) (hconv : Convex ℝ W)
    (hspan : span ℝ (W-W)=⊤) : ContinuouslyAttaining (LinearMap.ker l) W := by
  let M := LinearMap.ker l
  let C0 := (fun x : M=>(x:H2)) '' W
  let C := closure C0
  have hCne : C.Nonempty := (hne.image _).mono subset_closure
  have hCc : IsClosed C := isClosed_closure
  have hCb : IsBounded C := ((isometry_subtype_coe (s:=(M:Set H2))).lipschitz.isBounded_image hbound).closure
  have hCv : Convex ℝ C := (hconv.linear_image M.subtype).closure
  have hpre : (fun x : M=>(x:H2)) ⁻¹' C=W := by
    rw [←Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hclosed.closure_eq]
  have hwC (x : M) (hx : x∈W) : (x:H2)∈C := subset_closure ⟨x,hx,rfl⟩
  have hspanM : M≤span ℝ (C-C) := ambient_span_contains M subset_closure hspan
  have hv : ∃ x∈C,x∈M ∧ ∃ g : H2→L[ℝ]ℝ,g≠0 ∧ ∀ z∈C,g z≤g x := by
    by_cases hsub : C⊆(M:Set H2)
    · obtain ⟨g,hg⟩:=nonzero_continuous
      obtain ⟨x,hx,hmax⟩:=maximum_of_weak_compact (prior C hCc hCb hCv) hCne g
      exact ⟨x,hx,hsub hx,g,hg,hmax⟩
    · obtain ⟨z,hz,hzM⟩:=not_subset.mp hsub
      obtain ⟨w,hw⟩:=hne
      have hz0 : l (z-(w:H2))≠0 := by
        intro h
        have hwl : l (w:H2)=0 := w.property
        rw [map_sub,hwl,sub_zero] at h
        exact hzM h
      have hzs : z-(w:H2)∈span ℝ (C-C) := subset_span ⟨z,hz,w,hwC w hw,rfl⟩
      have hspanC : span ℝ (C-C)=⊤ := by
        apply top_le_iff.mp
        rw [←LinearMap.span_singleton_sup_ker_eq_top l hz0]
        exact sup_le (span_le.mpr (singleton_subset_iff.mpr hzs)) hspanM
      obtain ⟨x,hx,hxM⟩:=hselect C hCne hCc hCb hCv hspanC
      exact ⟨x,hx.1,hxM,hx.2⟩
  obtain ⟨x,hx,hxM,g,hg,hmax⟩:=hv
  let xM : M := ⟨x,hxM⟩
  have hxW : xM∈W := by rw [←hpre]; exact hx
  exact restrict_max M hdense W xM hxW g hg (fun y hy=>hmax y (hwC y hy))

theorem every_W_attains (prior : WeakCompactnessInput H2) (l : H2→ₗ[ℝ]ℝ)
    (hdense : Dense (LinearMap.ker l : Set H2))
    (hselect : ∀ C : Set H2,C.Nonempty→IsClosed C→IsBounded C→Convex ℝ C→
      span ℝ (C-C)=⊤→∃ x∈supportSet C,x∈LinearMap.ker l)
    (W : Set (LinearMap.ker l)) (hne : W.Nonempty) (hclosed : IsClosed W)
    (hbound : IsBounded W) (hconv : Convex ℝ W) : Attaining (LinearMap.ker l) W := by
  by_cases hspan : span ℝ (W-W)=⊤
  · obtain ⟨g,hg,x,hx,hmax⟩:=full_affine_attains prior l hdense hselect W hne hclosed hbound hconv hspan
    refine ⟨g.toLinearMap,?_ ,g.continuous.continuousOn,x,hx,hmax⟩
    intro he
    apply hg
    ext y
    exact DFunLike.congr_fun he y
  · exact proper_affine_attains _ hne hspan

#print axioms proper_affine_attains
#print axioms full_affine_attains
#print axioms every_W_attains
end
end Fonf
