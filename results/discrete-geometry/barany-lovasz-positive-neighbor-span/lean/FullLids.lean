import FaceGeometry
noncomputable section
open Set
namespace BL
variable {m : ℕ} (hm : 2≤m)
def start : Cap (Fin m) := (⟨0,by omega⟩,true)
lemma opp_start_ne : opp (start hm)≠start hm := by simp [opp,start]
lemma opp_start_ne_next : opp (start hm)≠cycle hm (start hm) := by
  simp [opp,start,cycle,nxt,show 1<m by omega]
lemma third_level_neg : level (start hm) (vertex (opp (start hm)))<0 :=
  lt_of_le_of_ne (polygon_support hm _ _).1 (fun h =>
    ((polygon_support hm _ _).2.mp h).elim (opp_start_ne hm) (opp_start_ne_next hm))
lemma full_pos (t : ℝ) : Full (pos hm t) := by
  let j := start hm
  have L := (polygon_support hm j j).2.mpr (Or.inl rfl)
  have R := (polygon_support hm j (cycle hm j)).2.mpr (Or.inr rfl)
  have D : level j (vertex (opp j))<0 := third_level_neg hm
  refine ⟨.old j true,.old (cycle hm j) true,.old (opp j) true,.old j false,
    fun p=>along j p.1,fun p=>level j p.1,fun p=>p.2,alongAff j,levelAff j,heightAff,?_⟩
  change det3 (along j (vertex (cycle hm j))-along j (vertex j))
    (level j (vertex (cycle hm j))-level j (vertex j)) (sign true-sign true)
    (along j (vertex (opp j))-along j (vertex j))
    (level j (vertex (opp j))-level j (vertex j)) (sign true-sign true)
    (along j (vertex j)-along j (vertex j)) (level j (vertex j)-level j (vertex j)) (sign false-sign true)≠0
  rw [along_left hm j,along_right hm j,L,R]
  norm_num [det3,sign]
  exact D.ne
lemma lid_nc (s : Bool) (t : ℝ) : NC (pos hm t) (lid (m:=m) s) := by
  let j := start hm
  have L := (polygon_support hm j j).2.mpr (Or.inl rfl)
  have R := (polygon_support hm j (cycle hm j)).2.mpr (Or.inr rfl)
  have D : level j (vertex (opp j))<0 := third_level_neg hm
  refine ⟨.old j s,⟨j,rfl⟩,.old (cycle hm j) s,⟨cycle hm j,rfl⟩,.old (opp j) s,⟨opp j,rfl⟩,
    fun p=>along j p.1,fun p=>level j p.1,alongAff j,levelAff j,?_⟩
  simp [pos,along_left hm j,along_right hm j,L,R,det2]
  linarith
include hm in
lemma lid_proper (s : Bool) : lid (m:=m) s≠univ := by
  intro h; have H : Vertex.a (start hm) 0 ∈ lid s := h.symm ▸ Set.mem_univ _
  obtain ⟨j,e⟩ := H; cases e
lemma lid_facet (s : Bool) (t : ℝ) : EFacet (pos hm t) (lid (m:=m) s) :=
  ⟨lid_proper hm s,lid_exposed hm s t,lid_nc hm s t⟩
lemma NC_not_pair {V : Type*} {p : V→Space} {S : Set V} (h : NC p S) (v w : V) : S≠{v,w} := by
  intro e; subst S
  obtain ⟨a,ha,b,hb,c,hc,f,g,_,_,hne⟩ := h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> apply hne <;> simp [det2] <;> ring
end BL
