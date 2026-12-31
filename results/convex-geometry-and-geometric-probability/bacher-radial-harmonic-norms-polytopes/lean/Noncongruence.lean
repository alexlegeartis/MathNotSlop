import PatternBodies
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section

def planeL (m : ℕ) : ℂ→ₗ[ℝ]Space m := ⟨⟨plane,plane_add⟩,plane_smul⟩
def partL (m : ℕ) : Space m→ₗ[ℝ]ℂ := ⟨⟨planePart,fun _ _=>rfl⟩,fun _ _=>rfl⟩

/-- The two original normals at 0 and 1 span the actual planar factor. -/
theorem normal_one_spans {n : ℕ} (hn : 2<n) (z : ℂ) : ∃a b : ℝ,z=a•normal n 0+b•normal n 1 := by
  let b:=z.im/(normal n 1).im
  let a:=z.re-b*(normal n 1).re
  have him := normal_one_im_pos hn
  refine ⟨a,b,?_⟩
  rw [normal_zero]
  apply Complex.ext
  · simp [Complex.real_smul,Complex.mul_re,a]
  · simp [Complex.real_smul,Complex.mul_im,b]; field_simp [him.ne'] <;> ring

/-- An ambient isometry preserving the original norm-one normal vectors
restricts to a genuine linear Euclidean isometry of the planar factor. -/
theorem restriction_plane {m n : ℕ} (hn : 2<n) (L : Space m≃ₗᵢ[ℝ]Space m)
    (h : ∀j : ℤ,∃i : Fin n,L (plane (normal n j))=plane (normal n (i.val:ℤ))) :
    ∃e : ℂ≃ₗᵢ[ℝ]ℂ,∀z,L (plane z)=plane (e z) := by
  let f : ℂ→ₗ[ℝ]ℂ := (partL m).comp (L.toLinearEquiv.toLinearMap.comp (planeL m))
  have hf (z : ℂ) : f z=planePart (L (plane z)) := rfl
  have H (z : ℂ) : L (plane z)=plane (f z) := by
    obtain ⟨a,b,hz⟩ := normal_one_spans hn z
    obtain ⟨i,hi⟩ := h 0
    obtain ⟨j,hj⟩ := h 1
    have H' : L (plane z)=plane (a•normal n (i.val:ℤ)+b•normal n (j.val:ℤ)) := by
      rw [hz,plane_add,plane_smul,plane_smul,map_add,map_smul,map_smul,hi,hj,plane_add,plane_smul,plane_smul]
    rw [hf,H',planePart_plane]
  let F : ℂ→ₗᵢ[ℝ]ℂ := ⟨f,fun z=>by have He:=congrArg norm (H z); rw [L.norm_map,plane_norm,plane_norm] at He; exact He.symm⟩
  have hsurj : Surjective F := LinearMap.injective_iff_surjective.mp F.injective
  exact ⟨LinearIsometryEquiv.ofSurjective F hsurj,H⟩

/-- The full family has no linear Euclidean congruence between distinct
binary masks. The norm-one normals identify the original plane, the
norm-<1 normals identify the cuts, and the planar isometry classification
reduces to the already checked cyclic/reflective obstruction. -/
theorem pattern_linear_noncongruent {m k : ℕ} (b c : Mask (k+1)) (hbc : b≠c)
    (L : Space m≃ₗᵢ[ℝ]Space m) : L '' patternBody m k b≠patternBody m k c := by
  intro h
  let n:=N (k+1)
  let T:=patternThreshold k
  have hn : 2<n := N_gt_two k
  have hN := normals_isometry_eq (allNormals_finite (m:=m) T (selected b)) (allNormals_finite (m:=m) T (selected c))
    (pattern_irredundant m k b) (pattern_irredundant m k c) L h
  have hNorm (j : ℤ) : ∃i : Fin n,L (plane (normal n j))=plane (normal n (i.val:ℤ)) := by
    obtain ⟨i,hi⟩ := normal_index_reduce (show 0<n by omega) j
    have hmem : plane (m:=m) (normal n j)∈patternNormals m k b := by
      rw [hi]; exact Or.inl (Or.inl ⟨i,rfl⟩)
    have hL : L (plane (normal n j))∈patternNormals m k c := by
      change L (plane (normal n j))∈allNormals T (selected c)
      rw [← hN]; exact mem_image_of_mem L hmem
    have hn' : ‖L (plane (normal n j))‖=1 := by rw [L.norm_map,plane_norm,normal_norm]
    exact allNormals_unit T (selected c) hL hn'
  obtain ⟨e,he⟩ := restriction_plane hn L hNorm
  obtain ⟨i0,hi0⟩ := hNorm 0
  have hfirst : e 1=normal n (i0.val:ℤ) := by
    apply plane_injective m
    rw [← he,← normal_zero n]; exact hi0
  have hCut (i : Fin n) (hi : i∈selected b) : ∃j∈selected c,e (middle n (i.val:ℤ))=middle n (j.val:ℤ) := by
    have hmem : cutNormal (m:=m) T i∈patternNormals m k b := Or.inr ⟨i,hi,rfl⟩
    have hL : L (cutNormal T i)∈patternNormals m k c := by
      change L (cutNormal T i)∈allNormals T (selected c)
      rw [← hN]; exact mem_image_of_mem L hmem
    have hn' : ‖L (cutNormal T i)‖<1 := by rw [L.norm_map]; exact cutNormal_norm_lt T i
    obtain ⟨j,hj,heq⟩ := allNormals_small T (selected c) hL hn'
    refine ⟨j,hj,?_⟩
    rw [cutNormal,cutNormal,map_smul,he] at heq
    have He := congrArg (fun z : Space m=>T.t•z) heq
    have htp : T.t≠0 := (zero_lt_one.trans T.gt_one).ne'
    have H : plane (m:=m) (e (middle n (i.val:ℤ)))=plane (middle n (j.val:ℤ)) := by
      simpa only [smul_smul,mul_inv_cancel₀ htp,one_smul] using He
    exact plane_injective m H
  obtain ⟨a,hcase⟩ := linear_isometry_complex e
  have ha : (a:ℂ)=normal n (i0.val:ℤ) := by
    rcases hcase with h|h
    · simpa [h,rotation_apply] using hfirst
    · simpa [h,rotation_apply,LinearIsometryEquiv.trans_apply] using hfirst
  have hindex (z : ℤ) (hz : z∈F b) : ∃i : Fin n,i∈selected b ∧ (i.val:ℤ)=z := by
    obtain ⟨hz0,hzn⟩ := F_bound b hz
    let i : Fin n := ⟨z.toNat,(Int.toNat_lt hz0).mpr hzn⟩
    have hi : (i.val:ℤ)=z := Int.toNat_of_nonneg hz0
    exact ⟨i,(selected_F b i).mpr (hi.symm ▸ hz),hi⟩
  rcases hcase with hrot|href
  · apply hbc
    apply F_translation b c (i0.val:ℤ)
    intro z hz
    obtain ⟨i,hi,hiz⟩ := hindex z hz
    obtain ⟨j,hj,H⟩ := hCut i hi
    rw [hrot,rotation_apply,ha,normal_mul_middle] at H
    have hh := (middle_eq_mod (show 0<n by omega) _ _).mp H
    have hjmod : (j.val:ℤ)%(n:ℤ)=(j.val:ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.is_lt)
    rw [hjmod] at hh
    change (z+(i0.val:ℤ))%(n:ℤ)∈F c
    rw [show z+(i0.val:ℤ)=(i0.val:ℤ)+(i.val:ℤ) by rw [← hiz]; ring,hh]
    exact (selected_F c j).mp hj
  · apply F_no_reflection b c ((i0.val:ℤ)-1)
    intro z hz
    obtain ⟨i,hi,hiz⟩ := hindex z hz
    obtain ⟨j,hj,H⟩ := hCut i hi
    rw [href,LinearIsometryEquiv.trans_apply,rotation_apply,ha] at H
    change normal n (i0.val:ℤ)*star (middle n (i.val:ℤ))=middle n (j.val:ℤ) at H
    rw [middle_conj,normal_mul_middle] at H
    have hh := (middle_eq_mod (show 0<n by omega) _ _).mp H
    have hjmod : (j.val:ℤ)%(n:ℤ)=(j.val:ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.is_lt)
    rw [hjmod] at hh
    change ((i0.val:ℤ)-1-z)%(n:ℤ)∈F c
    rw [← hiz,show (i0.val:ℤ)-1-(i.val:ℤ)=(i0.val:ℤ)+(-(i.val:ℤ)-1) by ring,hh]
    exact (selected_F c j).mp hj

theorem pattern_rigid_noncongruent {m k : ℕ} (b c : Mask (k+1)) (hbc : b≠c)
    (L : Space m≃ₗᵢ[ℝ]Space m) (a : Space m) :
    (fun x=>L x+a) '' patternBody m k b≠patternBody m k c := by
  intro h
  have hzero := rigid_shift_zero (pattern_polytope m k c).1.isBounded (pattern_zero m k c)
    (fun x hx=>pattern_symmetric m k b hx) (fun x hx=>pattern_symmetric m k c hx) L a h
  apply pattern_linear_noncongruent b c hbc L
  simpa [hzero] using h
end
end Bacher
