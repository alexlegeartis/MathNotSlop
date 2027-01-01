import Cancel
import Rank
import Global
namespace Honey
noncomputable section
abbrev Assignment := Cell → Raw
def globalDelta (W : Anchor → Move) (v : Cell) : Raw := by
  classical
  exact if h : ∃ q : Anchor × Fin 24, moveVertex q=v then W (Classical.choose h).1 (Classical.choose h).2 else 0
theorem globalDelta_value (W : Anchor → Move) (q : Anchor × Fin 24) :
    globalDelta W (moveVertex q)=W q.1 q.2 := by
  unfold globalDelta
  rw [dif_pos ⟨q,rfl⟩]
  have E := moveVertex_inj (Classical.choose_spec (show ∃ r : Anchor × Fin 24, moveVertex r=moveVertex q from ⟨q,rfl⟩))
  rw [E]
theorem global_to_local (W : Anchor → Move) (a : Anchor) (i : Fin 19) (k : Fin 6) :
    globalDelta W (vertex (join (a,i)) k) = lookup (vertex (cluster i) k) (W a) := by
  by_cases h : ∃ m, movable m=vertex (cluster i) k
  · obtain ⟨m,hm⟩ := h
    have H : vertex (join (a,i)) k=moveVertex (a,m) := by
      simp only [join,vertex_add,moveVertex,hm]
    rw [H,globalDelta_value,← hm,lookup_value]
  · have H : ¬∃ q : Anchor × Fin 24, moveVertex q=vertex (join (a,i)) k := by
      rintro ⟨⟨b,m⟩,hb⟩
      have E : anc (join (a,i))=b := translated_M_occurs b m _ _ hb.symm
      rw [anc_join] at E
      subst b
      have H' := add_left_cancel (show center a.val+movable m=center a.val+vertex (cluster i) k by
        simpa only [moveVertex,join,vertex_add] using hb)
      exact h ⟨m,H'⟩
    simp [globalDelta,H,lookup_zero _ _ h]
def globalRaw (t : ℝ) (W : Anchor → Move) : Assignment :=
  fun v => base t v + globalDelta W v
def polygon (p : Assignment) (c : Cell) : Polygon := fun k => physical (p (vertex c k))
theorem globalRaw_local (t : ℝ) (W : Anchor → Move) (a : Anchor) (i : Fin 19) (k : Fin 6) :
    globalRaw t W (vertex (join (a,i)) k) = cast (center a.val)+locRaw t (W a) i k := by
  unfold globalRaw
  rw [global_to_local]
  simp only [locRaw,join,vertex_add,base_translate,add_assoc]
theorem polygon_local (t : ℝ) (W : Anchor → Move) (a : Anchor) (i : Fin 19) :
    polygon (globalRaw t W) (join (a,i)) = fun k => physical (cast (center a.val))+locPoly t (W a) i k := by
  funext k
  simp [polygon,globalRaw_local,physical_add,locPoly]
theorem global_area (t : ℝ) (W : Anchor → Move) (H : ∀ a, constraint t (W a)=constraint t 0) (c : Cell) :
    area (polygon (globalRaw t W) c)=3*s := by
  rw [← join_split c,polygon_local,area_translate]
  exact fixed_area_phys _ _ _ (constraint_all_area _ _ (H _) _)
theorem global_perimeter (t : ℝ) (W : Anchor → Move) (H : ∀ a, constraint t (W a)=constraint t 0) (c : Cell) :
    perimeter (polygon (globalRaw t W) c)=perimeter (basePoly t 0) := by
  rw [← join_split c,polygon_local,perimeter_translate]
  exact fixed_perim_phys _ _ _ (constraint_perim _ _ (H _) _)
theorem edge_global (t : ℝ) (W : Anchor → Move) (a : Anchor) (i : Fin 19) (k : Fin 6) :
    len (side (polygon (globalRaw t W) (join (a,i))) k)=edgeLen t (W a) i k/2 := by
  rw [polygon_local]
  simp only [side,locPoly,add_sub_add_left_eq_sub,← physical_sub,len_phys,edgeLen]
theorem global_separated (t : ℝ) (W : Anchor → Move)
    (H : ∀ (a b : Anchor) (i j : Fin 19), (a,i)≠(b,j) → ∀ σ : Fin 6 ≃ Fin 6, dihedral σ →
      ∃ k, edgeLen t (W a) i k ≠ edgeLen t (W b) j (σ k))
    (c d : Cell) (hcd : c≠d) (σ : Fin 6 ≃ Fin 6) (hσ : dihedral σ) :
    ∃ k, len (side (polygon (globalRaw t W) c) k) ≠ len (side (polygon (globalRaw t W) d) (σ k)) := by
  have E : (anc c,ci c) ≠ (anc d,ci d) := fun h => hcd (by simpa only [join_split] using congrArg join h)
  obtain ⟨k,hk⟩ := H (anc c) (anc d) (ci c) (ci d) E σ hσ
  refine ⟨k,?_⟩
  rw [← join_split c,← join_split d,edge_global,edge_global]
  intro eq
  apply hk
  linarith
end
end Honey
