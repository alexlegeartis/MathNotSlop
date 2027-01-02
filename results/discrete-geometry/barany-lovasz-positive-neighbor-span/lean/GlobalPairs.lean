import FullLids
import Edges
noncomputable section
open Set
namespace BL
variable {m : ℕ} (hm : 2≤m)
abbrev V (m : ℕ) := Vertex (Fin m)
abbrev FIdx (m : ℕ) := Bool ⊕ (Cap (Fin m) × LocalF)
def listedSet : FIdx m→Set (V m)
  | .inl s => lid s
  | .inr (j,f) => faceVerts hm j f
def pairOf (v w a b : V m) : Prop := (v=a ∧ w=b) ∨ (v=b ∧ w=a)
def listedEdge : FIdx m→V m→V m→Prop
  | .inl s,v,w => ∃ j : Cap (Fin m), pairOf v w (.old j s) (.old (cycle hm j) s)
  | .inr (j,f),v,w => ∃ e∈localEdges f, pairOf v w (inCap hm j e.1) (inCap hm j e.2)
lemma va_set (j : Cap (Fin m)) (i : Fin 4) : faceVerts hm j (.va i) =
    {outer (cycle hm) j i,outer (cycle hm) j (i+1),.a j i} := by
  simp [faceVerts,localFace,inCap,Set.image_insert_eq,Set.image_singleton]
lemma va_lid_top (j : Cap (Fin m)) : faceVerts hm j (.va 0) ∩ lid true =
    {Vertex.old j true,Vertex.old (cycle hm j) true} := by
  rw [va_set hm]; ext w; simp [outer,lid]; constructor
  · rintro ⟨h,hh⟩; rcases h with h|h|h <;> subst w <;> simp_all
  · have H (k : Cap (Fin m)) : ∃ a, (a,false)=k ∨ (a,true)=k := by rcases k with ⟨a,b⟩; exact ⟨a,by cases b <;> simp⟩
    rintro (rfl|rfl) <;> simp <;> exact H _
lemma va_lid_bottom (j : Cap (Fin m)) : faceVerts hm j (.va 2) ∩ lid false =
    {Vertex.old (cycle hm j) false,Vertex.old j false} := by
  rw [va_set hm]; ext w; simp [outer,lid,Fin.add_def,Matrix.cons_val_two,Matrix.cons_val_three]; constructor
  · rintro ⟨h,hh⟩; rcases h with h|h|h <;> subst w <;> simp_all
  · have H (k : Cap (Fin m)) : ∃ a, (a,false)=k ∨ (a,true)=k := by rcases k with ⟨a,b⟩; exact ⟨a,by cases b <;> simp⟩
    rintro (rfl|rfl) <;> simp <;> exact H _
lemma va_vertical (j : Cap (Fin m)) : faceVerts hm j (.va 1) ∩ faceVerts hm (cycle hm j) (.va 3) =
    {Vertex.old (cycle hm j) true,Vertex.old (cycle hm j) false} := by
  rw [va_set hm,va_set hm]
  ext w; simp [outer,Fin.add_def,Matrix.cons_val_two,Matrix.cons_val_three,cycle_ne hm j,Ne.symm (cycle_ne hm j)]
  constructor
  · rintro ⟨h,hh⟩; rcases h with h|h|h <;> subst w <;> simp_all [cycle_ne hm j,Ne.symm (cycle_ne hm j)]
  · rintro (rfl|rfl) <;> simp
lemma va_prev (j : Cap (Fin m)) : faceVerts hm j (.va 3) ∩ faceVerts hm ((cycle hm).symm j) (.va 1) =
    {Vertex.old j false,Vertex.old j true} := by
  have h := va_vertical hm ((cycle hm).symm j)
  simpa [inter_comm,Set.pair_comm] using h
lemma local_inter_pair (j : Cap (Fin m)) (f g : LocalF) (e : LocalV×LocalV)
    (H : localFace f∩localFace g = {e.1,e.2}) :
    faceVerts hm j f∩faceVerts hm j g = {inCap hm j e.1,inCap hm j e.2} := by
  rw [faceVerts_inter hm j f g,H]; simp [Set.image_insert_eq,Set.image_singleton]
lemma listed_pair (i : FIdx m) (v w : V m) (h : listedEdge hm i v w) :
    v≠w ∧ ∃ j : FIdx m, listedSet hm i ∩ listedSet hm j = {v,w} := by
  cases i with
  | inl s =>
    obtain ⟨j,h⟩ := h
    have H : Vertex.old j s≠Vertex.old (cycle hm j) s := by intro e; exact cycle_ne hm j (Vertex.old.inj e).1.symm
    cases s
    · have h0 := va_lid_bottom hm j
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨H,⟨.inr (j,.va 2),by simpa [listedSet,inter_comm,Set.pair_comm] using h0⟩⟩
      · exact ⟨H.symm,⟨.inr (j,.va 2),by simpa [listedSet,inter_comm] using h0⟩⟩
    · have h0 := va_lid_top hm j
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨H,⟨.inr (j,.va 0),by simpa [listedSet,inter_comm] using h0⟩⟩
      · exact ⟨H.symm,⟨.inr (j,.va 0),by simpa [listedSet,inter_comm,Set.pair_comm] using h0⟩⟩
  | inr jf =>
    rcases jf with ⟨j,f⟩
    obtain ⟨e,he,h⟩ := h
    have hd : inCap hm j e.1≠inCap hm j e.2 := fun h=>local_edge_distinct f e he (inCap_inj hm j h)
    have hp : ∃ k : FIdx m, faceVerts hm j f ∩ listedSet hm k={inCap hm j e.1,inCap hm j e.2} := by
      by_cases ho : outerEdge e=true
      · obtain ⟨a,rfl,rfl⟩ := local_outer_edges f e he ho
        fin_cases a
        · exact ⟨.inl true, by simpa [listedSet,inCap,outer] using va_lid_top hm j⟩
        · exact ⟨.inr (cycle hm j,.va 3),by simpa [listedSet,inCap,outer,Fin.add_def,Matrix.cons_val_two] using va_vertical hm j⟩
        · exact ⟨.inl false,by simpa [listedSet,inCap,outer,Fin.add_def,Matrix.cons_val_two,Matrix.cons_val_three] using va_lid_bottom hm j⟩
        · exact ⟨.inr ((cycle hm).symm j,.va 1),by simpa [listedSet,inCap,outer,Fin.add_def,Matrix.cons_val_three] using va_prev hm j⟩
      · have ho' : outerEdge e=false := by cases h : outerEdge e <;> simp_all
        obtain ⟨g,_,H⟩ := local_mate f e he ho'
        exact ⟨.inr (j,g),local_inter_pair hm j f g e H⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hd,hp⟩
    · obtain ⟨k,hk⟩ := hp
      exact ⟨hd.symm,k,by simpa only [listedSet,Set.pair_comm] using hk⟩
lemma listed_edge_members (i : FIdx m) (v w : V m) (h : listedEdge hm i v w) :
    v∈listedSet hm i ∧ w∈listedSet hm i := by
  obtain ⟨_,j,hp⟩ := listed_pair hm i v w h
  have hv : v∈({v,w}:Set (V m)) := by simp
  have hw : w∈({v,w}:Set (V m)) := by simp
  rw [←hp] at hv hw
  exact ⟨hv.1,hw.1⟩
end BL
