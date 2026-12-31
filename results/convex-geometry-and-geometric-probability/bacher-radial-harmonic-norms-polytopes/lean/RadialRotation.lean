import RadialSuperposition
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section

theorem base_normals_rotate_mem {m n : ℕ} (hn : 0<n) (j : ℤ) {a : Space m} (ha : a∈baseNormals m n) :
    rotate m n j a∈baseNormals m n := by
  rcases ha with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [rotate_normal]
    obtain ⟨i,hi⟩ := normal_index_reduce hn (j+(i.val:ℤ))
    rw [hi]; exact Or.inl ⟨i,rfl⟩
  · rw [map_smul,rotate_axes]; exact Or.inr (Or.inl ⟨i,rfl⟩)
  · rw [map_smul,rotate_axes]; exact Or.inr (Or.inr ⟨i,rfl⟩)

theorem base_normals_rotate (m n : ℕ) (hn : 0<n) (j : ℤ) :
    rotate m n j '' baseNormals m n=baseNormals m n := by
  refine Subset.antisymm (by rintro _ ⟨a,ha,rfl⟩; exact base_normals_rotate_mem hn j ha) ?_
  intro x hx
  refine ⟨rotate m n (-j) x,base_normals_rotate_mem hn (-j) hx,?_⟩
  rw [rotate_add,add_neg_cancel,rotate_zero]

theorem single_normals_rotate {m n : ℕ} (hn : 0<n) (T : Threshold n) (i : Fin n) :
    rotate m n (i.val:ℤ) '' allNormals (m:=m) T {⟨0,hn⟩}=allNormals T {i} := by
  unfold allNormals
  rw [image_union,base_normals_rotate m n hn,image_image,image_singleton,image_singleton]
  congr 2
  simp only [Function.comp_apply,cutNormal,map_smul,rotate_middle,Int.cast_ofNat,Nat.cast_zero,add_zero]

theorem gauge_isometry_image {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Set H) (L : H≃ₗᵢ[ℝ]H) (x : H) : gauge (L '' A) (L x)=gauge A x := by
  unfold gauge gaugeValues
  congr 1
  rw [image_image]
  congr 1
  have he : (fun a=>⟪a,L x⟫_ℝ) ∘ L=(fun a=>⟪a,x⟫_ℝ) := funext (fun a=>L.inner_map_map a x)
  exact congrArg (fun f : H→ℝ=>f '' A) he

theorem base_radial_rotate {m n : ℕ} (hn : 0<n) (j : ℤ) (x : Space m) :
    radial (baseNormals m n) (rotate m n j x)=radial (baseNormals m n) x := by
  have H := gauge_isometry_image (baseNormals m n) (rotate m n j) x
  rw [base_normals_rotate m n hn j] at H
  exact congrArg Inv.inv H

theorem single_radial_rotate {m n : ℕ} (hn : 0<n) (T : Threshold n) (i : Fin n) (x : Space m) :
    radial (allNormals (m:=m) T {i}) x=radial (allNormals T {⟨0,hn⟩}) (rotate m n (-(i.val:ℤ)) x) := by
  unfold radial
  rw [← single_normals_rotate hn T i,← rotate_symm_apply]
  conv_lhs=>rw [← (rotate m n (i.val:ℤ)).apply_symm_apply x]
  rw [gauge_isometry_image]
end
end Bacher
