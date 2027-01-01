import Meet
import RawInterior
open Set
namespace Honey
noncomputable section
theorem reference_input : ReferenceInput := by
  refine ⟨?_,?_,?_⟩
  · intro p
    obtain ⟨c,hc⟩ := raw_cover (physHomeo.symm p)
    exact ⟨c,by rw [← phys_tile]; exact ⟨_,hc,physHomeo.apply_symm_apply p⟩⟩
  · intro c d hcd
    have H : refTile c ∩ refTile d=physHomeo '' (rawTile c ∩ rawTile d) := by
      rw [Set.image_inter physHomeo.injective,phys_tile,phys_tile]
    rcases raw_meet_all c d hcd with dis|⟨i,j,hij,E⟩
    · exact Or.inl (by rw [H,dis,image_empty])
    · right; left
      refine ⟨i,j,hij,?_⟩
      change refTile c ∩ refTile d=OnEdge cast c i
      rw [H,E,phys_segment]
      rfl
  · intro c d hcd
    rw [← phys_tile,← phys_tile,← physHomeo.image_interior,← physHomeo.image_interior]
    exact (raw_disjoint c d hcd).image (physHomeo.injective.injOn : Set.InjOn physHomeo Set.univ)
      (subset_univ _) (subset_univ _)
theorem ref_base (c : Cell) : ref c=basePoly 0 c := by
  funext i; simp [ref,basePoly,base]
theorem ref_side (c : Cell) (i : Fin 6) : side (ref c) i=side (ref 0) i := by
  rw [ref_base,ref_base]
  have E : basePoly 0 c = fun k => physical (cast (center c))+basePoly 0 0 k := by
    funext k; simpa using basePoly_translate 0 c 0 k
  rw [E]
  simp [side]
def refSides : Fin 6 → Raw := ![(-1/2,s),(-1,0),(-1/2,-s),(1/2,-s),(1,0),(1/2,s)]
def refNextSides : Fin 6 → Raw := ![(-1,0),(-1/2,-s),(1/2,-s),(1,0),(1/2,s),(-1/2,s)]
theorem refSides_succ : ∀ i : Fin 6, refSides (i+1)=refNextSides i := by
  intro i; fin_cases i <;> rfl
theorem ref_zero_side : side (ref 0) = refSides := by
  funext i
  unfold side ref vertex
  rw [center_zero,zero_add,zero_add,offset_succ]
  fin_cases i <;> apply Prod.ext <;> norm_num [physical,cast,offset,nextOffset,refSides]
theorem regular_side (c : Cell) (i : Fin 6) : len (side (ref c) i)=1 := by
  rw [ref_side,ref_zero_side]
  have H : lensq (refSides i)=1 := by
    fin_cases i <;> simp [lensq,dot,refSides] <;> nlinarith [s_sq]
  unfold len
  rw [H,Real.sqrt_one]
theorem regular_angle (c : Cell) (i : Fin 6) :
    dot (side (ref c) i) (side (ref c) (i+1))=1/2 := by
  rw [ref_side c i,ref_side c (i+1),ref_zero_side,refSides_succ]
  fin_cases i <;> norm_num [dot,refSides,refNextSides] <;> nlinarith [s_sq]
theorem regular_area (c : Cell) : area (ref c)=3*s := by rw [ref_base,base_area]
end
end Honey
