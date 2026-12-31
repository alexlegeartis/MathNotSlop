import Completion
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Isometric change of coordinates, preserving exactly constant width. -/
def transport {d : ℝ} (f : E ≃ₗᵢ[ℝ] F) (A : WB E d) : WB F d where
  K := f '' A.K
  compact := A.compact.image f.continuous
  nonempty := A.nonempty.image _
  convex := A.convex.linear_image f.toLinearEquiv.toLinearMap
  bound := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [f.isometry.dist_eq]; exact A.bound x hx y hy
  antipodal := by
    intro w hw
    have hu : ‖f.symm w‖=1 := by rw [f.symm.norm_map,hw]
    obtain ⟨x,hx,y,hy,he⟩ := A.antipodal (f.symm w) hu
    refine ⟨f x,mem_image_of_mem _ hx,f y,mem_image_of_mem _ hy,?_⟩
    rw [←map_sub,he,map_smul,f.apply_symm_apply]

lemma transport_haus {d : ℝ} (f : E ≃ₗᵢ[ℝ] F) (A B : WB E d) :
    hausdorffDist (transport f A).K (transport f B).K = hausdorffDist A.K B.K :=
  hausdorffDist_image f.isometry

lemma transport_plus {d : ℝ} (hd : 0<d) (f : E ≃ₗᵢ[ℝ] F)
    (A : WB E d) (u : E) (hu : ‖u‖=1) :
    f (plus A u hu) = plus (transport f A) (f u) (by rwa [f.norm_map]) := by
  obtain ⟨hx,y,hy,he⟩ := plus_data A u hu
  apply max_unique hd (transport f A) (f u) (by rwa [f.norm_map])
  apply support_of_diameter hd (transport f A) (y:=f y) (by rwa [f.norm_map])
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [←map_sub,he,map_smul]

variable [FiniteDimensional ℝ E]

/-- Actual orthogonal projection to any subspace, via the Euclidean direct sum. -/
noncomputable def planeProject {d : ℝ} (L : Submodule ℝ E) (C : WB E d) : WB L d :=
  project (transport L.orthogonalDecomposition C)

lemma planeProject_carrier {d : ℝ} (L : Submodule ℝ E) (C : WB E d) :
    (planeProject L C).K = L.orthogonalProjectionOnto '' C.K := by
  change fst '' (L.orthogonalDecomposition '' C.K)=_
  rw [Set.image_image]
  congr 1

lemma decompose_subspace (L : Submodule ℝ E) (u : L) :
    L.orthogonalDecomposition (u:E) = embed (Z:=Lᗮ) u := by
  rw [L.orthogonalDecomposition_apply,L.orthogonalProjectionOnto_mem_subspace_eq_self]
  have h : (u:E)∈(Lᗮ)ᗮ := L.le_orthogonal_orthogonal u.property
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h]
  rfl

lemma planeProject_plus {d : ℝ} (hd : 0<d) (L : Submodule ℝ E) (C : WB E d)
    (u : L) (hu : ‖u‖=1) :
    L.orthogonalProjectionOnto (plus C (u:E) hu) = plus (planeProject L C) u hu := by
  rw [←L.fst_orthogonalDecomposition_apply]
  have he := transport_plus hd L.orthogonalDecomposition C (u:E) hu
  have hc : ∀ {v w : Full L Lᗮ} (hv : ‖v‖=1) (hw : ‖w‖=1), v=w → plus (transport L.orthogonalDecomposition C) v hv=plus (transport L.orthogonalDecomposition C) w hw := by
    intro v w hv hw h
    subst w
    rfl
  have he' := he.trans (hc _ (embed_unit hu) (decompose_subspace L u))
  rw [he']
  exact project_plus hd (transport L.orthogonalDecomposition C) u hu

end Baz
