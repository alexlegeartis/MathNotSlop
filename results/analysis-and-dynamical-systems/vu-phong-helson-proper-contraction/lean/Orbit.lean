import Hull
open Filter Topology Set NormedSpace TopologicalSpace
open scoped Pointwise ComplexOrder
namespace Helson
noncomputable section
abbrev ZSpace (E : Set ℂ) := ↥(suppSpace E)
instance (E : Set ℂ) : CompleteSpace (ZSpace E) := (supp_closed E).completeSpace_coe
variable {E : Set ℂ}
def shiftZ (n : ℤ) : ZSpace E ≃ₗᵢ[ℂ] ZSpace E :=
  { toFun := fun g=>⟨shift n g,shift_support n g.property⟩
    invFun := fun g=>⟨shift (-n) g,shift_support (-n) g.property⟩
    left_inv := fun g=>by apply Subtype.ext; simp
    right_inv := fun g=>by apply Subtype.ext; simp
    map_add' := fun a b=>by apply Subtype.ext; exact map_add (shift n) _ _
    map_smul' := fun a b=>by apply Subtype.ext; exact map_smul (shift n) _ _
    norm_map' := fun g=> (shift n).norm_map g.val }
@[simp] lemma shiftZ_map_zero (n : ℤ) : shiftZ n (0:ZSpace E)=0 := by
  apply Subtype.ext
  change shift n (0:C0)=0
  exact map_zero (shift n)
@[simp] lemma shiftZ_zero (g : ZSpace E) : shiftZ 0 g=g := by apply Subtype.ext; exact shift_zero _
@[simp] lemma shiftZ_add (n m : ℤ) (g : ZSpace E) : shiftZ n (shiftZ m g)=shiftZ (n+m) g := by apply Subtype.ext; exact shift_comp _ _ _
def orbitK (g : ZSpace E) : Set (ZSpace E) := insert 0 (Set.range fun n : ℤ=>shiftZ n g)
def orbitW (g : ZSpace E) : Set (ZSpace E) := closedAbsConvexHull ℂ (orbitK g)
lemma orbit_weak (D : C0Dual) (g : ZSpace E) : IsCompact (toWeakSpace ℂ (ZSpace E) '' orbitK g) := by
  have H : Tendsto (fun n : ℤ => toWeakSpace ℂ (ZSpace E) (shiftZ n g)) cofinite (𝓝 0) := by
    refine weak_null (Y:=ZSpace E) (f:=fun n : ℤ=>shiftZ n g) ?_
    intro f
    obtain ⟨F,hF,_⟩:=exists_extension_norm_eq (suppSpace E) f
    have h := shift_weak D g.val F
    have he (n : ℤ) : F (shift n g.val) = f (shiftZ n g) := hF (shiftZ n g)
    simpa only [he] using h
  have h := H.isCompact_insert_range_of_cofinite
  simpa only [orbitK,Set.image_insert_eq,map_zero,← Set.range_comp'] using h
lemma orbitK_inv (g : ZSpace E) (n : ℤ) (z : ZSpace E) : shiftZ n z ∈ orbitK g ↔ z∈orbitK g := by
  constructor
  · rintro (hz|⟨m,hm⟩)
    · have he : shiftZ n z=shiftZ n (0:ZSpace E) := hz.trans (shiftZ_map_zero (E:=E) n).symm
      exact Or.inl ((shiftZ n).injective he)
    · right; refine ⟨m-n,?_⟩
      apply (shiftZ n).injective
      simpa only [shiftZ_add,show n+(m-n)=m by omega] using hm
  · rintro (rfl|⟨m,rfl⟩)
    · exact Or.inl (shiftZ_map_zero (E:=E) n)
    · exact Or.inr ⟨n+m,(shiftZ_add n m g).symm⟩
lemma orbitW_inv (g : ZSpace E) (n : ℤ) (z : ZSpace E) : shiftZ n z∈orbitW g ↔ z∈orbitW g := hull_invariant _ _ (orbitK_inv g n) z
end
end Helson
