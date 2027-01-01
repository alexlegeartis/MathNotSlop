import Physical
namespace Honey
open Set
def neighbor : Fin 6 → Cell := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
theorem neighbor_range (v : Cell) :
  v ∈ ({(0,1),(0,-1),(1,0),(1,-1),(-1,0),(-1,1)} : Finset Cell) → ∃ i : Fin 6, neighbor i=v := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨1,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨2,rfl⟩
def nextOffset : Fin 6 → Cell := ![(1,1),(-1,1),(-2,0),(-1,-1),(1,-1),(2,0)]
theorem offset_succ : ∀ i : Fin 6, offset (i+1)=nextOffset i := by decide +kernel
theorem zero_meet (i : Fin 6) :
    rawTile 0 ∩ rawTile (neighbor i) = segment ℝ (cast (offset i)) (cast (offset (i+1))) := by
  rw [offset_succ]
  fin_cases i
  · ext ⟨x,y⟩
    norm_num [rawTile,hex,center,neighbor,offset,nextOffset,cast,Set.mem_inter_iff,segment,Prod.ext_iff,smul_eq_mul]
    constructor
    · rintro ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆⟩⟩
      refine ⟨1-(y),?_,(y),?_,?_,?_,?_⟩ <;> linarith
    · rintro ⟨a,b,ha,hb,hab,hx,hy⟩
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith
  · ext ⟨x,y⟩
    norm_num [rawTile,hex,center,neighbor,offset,nextOffset,cast,Set.mem_inter_iff,segment,Prod.ext_iff,smul_eq_mul]
    constructor
    · rintro ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆⟩⟩
      refine ⟨1-((1-x)/2),?_,((1-x)/2),?_,?_,?_,?_⟩ <;> linarith
    · rintro ⟨a,b,ha,hb,hab,hx,hy⟩
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith
  · ext ⟨x,y⟩
    norm_num [rawTile,hex,center,neighbor,offset,nextOffset,cast,Set.mem_inter_iff,segment,Prod.ext_iff,smul_eq_mul]
    constructor
    · rintro ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆⟩⟩
      refine ⟨1-(1-y),?_,(1-y),?_,?_,?_,?_⟩ <;> linarith
    · rintro ⟨a,b,ha,hb,hab,hx,hy⟩
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith
  · ext ⟨x,y⟩
    norm_num [rawTile,hex,center,neighbor,offset,nextOffset,cast,Set.mem_inter_iff,segment,Prod.ext_iff,smul_eq_mul]
    constructor
    · rintro ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆⟩⟩
      refine ⟨1-(-y),?_,(-y),?_,?_,?_,?_⟩ <;> linarith
    · rintro ⟨a,b,ha,hb,hab,hx,hy⟩
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith
  · ext ⟨x,y⟩
    norm_num [rawTile,hex,center,neighbor,offset,nextOffset,cast,Set.mem_inter_iff,segment,Prod.ext_iff,smul_eq_mul]
    constructor
    · rintro ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆⟩⟩
      refine ⟨1-((x+1)/2),?_,((x+1)/2),?_,?_,?_,?_⟩ <;> linarith
    · rintro ⟨a,b,ha,hb,hab,hx,hy⟩
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith
  · ext ⟨x,y⟩
    norm_num [rawTile,hex,center,neighbor,offset,nextOffset,cast,Set.mem_inter_iff,segment,Prod.ext_iff,smul_eq_mul]
    constructor
    · rintro ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆⟩⟩
      refine ⟨1-(1+y),?_,(1+y),?_,?_,?_,?_⟩ <;> linarith
    · rintro ⟨a,b,ha,hb,hab,hx,hy⟩
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith

theorem raw_tile_translate_add (a b : Cell) :
    rawTile (a+b) = (fun x : Raw => cast (center a)+x) '' rawTile b := by
  ext p
  constructor
  · intro hp
    refine ⟨p-cast (center a),?_,by abel⟩
    change hex ((p-cast (center a)).1-(center b).1) ((p-cast (center a)).2-(center b).2)
    change hex (p.1-(center (a+b)).1) (p.2-(center (a+b)).2) at hp
    rw [center_add] at hp
    push_cast at hp
    simpa [cast,sub_sub] using hp
  · rintro ⟨p,hp,rfl⟩
    change hex ((cast (center a)+p).1-(center (a+b)).1) ((cast (center a)+p).2-(center (a+b)).2)
    rw [center_add]
    push_cast
    change hex (p.1-(center b).1) (p.2-(center b).2) at hp
    simpa [cast] using hp
theorem raw_meet (c : Cell) (i : Fin 6) :
    rawTile c ∩ rawTile (c+neighbor i) =
      segment ℝ (cast (vertex c i)) (cast (vertex c (i+1))) := by
  have E := raw_tile_translate_add c 0
  rw [add_zero] at E
  rw [E,raw_tile_translate_add c (neighbor i),← Set.image_inter (show Function.Injective (fun x : Raw => cast (center c)+x) from fun _ _ h => add_left_cancel h),zero_meet,segment_translate_image]
  simp [vertex,cast_add]
theorem reverse_side (c : Cell) (i : Fin 6) : sameSide c (c+neighbor i) i (i+3) := by
  unfold sameSide
  fin_cases i <;> constructor <;> apply Prod.ext <;>
    simp [vertex,neighbor,center,offset] <;> ring
theorem raw_meet_all (c d : Cell) (hcd : c≠d) :
    rawTile c ∩ rawTile d = ∅ ∨
    ∃ i j : Fin 6, sameSide c d i j ∧
      rawTile c ∩ rawTile d=segment ℝ (cast (vertex c i)) (cast (vertex c (i+1))) := by
  by_cases h : (rawTile c ∩ rawTile d).Nonempty
  · obtain ⟨p,hp,hq⟩ := h
    obtain ⟨i,hi⟩ := neighbor_range (d-c) (raw_neighbor hp hq hcd)
    have E : d=c+neighbor i := by rw [hi]; abel
    exact Or.inr ⟨i,i+3, by rw [E]; exact reverse_side c i,by rw [E,raw_meet]⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)
end Honey
