import Hulls
import Blocks
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
namespace Burton
open Set
open scoped BigOperators

abbrev Port := Site×Fin 7
abbrev OpenCluster (η:Color) := {C:Finset Site // Cluster η C}
abbrev Seed := Site→Bit
abbrev Observed := Site→Fin 9→Bit

def offset : Fin 7→Site := ![(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)]
def dst (p:Port) : Site := p.1+offset p.2
def centerPort (z:Site) : Port := (z,0)

theorem dst_center (z:Site) : dst (centerPort z)=z := by simp [dst,centerPort,offset]

theorem dst_adj (p:Port) (hp:p.2≠0) : Adj p.1 (dst p) := by
  rcases p with ⟨z,i⟩
  fin_cases i <;> simp [dst,offset,Adj] at hp ⊢ <;> omega

theorem adj_dest {x y:Site} (h:Adj x y) : ∃i:Fin 7,i≠0 ∧ dst (x,i)=y := by
  rcases h with h|h|h|h|h|h
  · use 1; simp [dst,offset,Prod.ext_iff]; omega
  · use 2; simp [dst,offset,Prod.ext_iff]; omega
  · use 3; simp [dst,offset,Prod.ext_iff]; omega
  · use 4; simp [dst,offset,Prod.ext_iff]; omega
  · use 5; simp [dst,offset,Prod.ext_iff]; omega
  · use 6; simp [dst,offset,Prod.ext_iff]; omega

def nearFin (C:Finset Site) : Finset Site :=
  C.biUnion (fun z=>(Finset.univ:Finset (Fin 7)).image fun i=>dst (z,i))

theorem mem_nearFin (C:Finset Site) (x:Site) : x∈nearFin C ↔ x∈Near (C:Set Site) := by
  constructor
  · intro hx
    obtain ⟨z,hz,hx⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hx
    subst x
    by_cases h:i=0
    · subst i
      exact Or.inl (by rw [show dst (z,0)=z from dst_center z]; exact hz)
    · exact Or.inr ⟨z,hz,adj_symm (dst_adj (z,i) h)⟩
  · intro hx
    rcases hx with hx|⟨z,hz,ha⟩
    · exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,dst_center x⟩⟩
    · obtain ⟨i,hi,he⟩:=adj_dest (adj_symm ha)
      exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩⟩

def ownsPort (C:Finset Site) (p:Port) : Prop :=
  (p.1∈C ∧ p.2=0) ∨ (p.1∉C ∧ p.2≠0 ∧ dst p∈C)
instance ownsDec (C:Finset Site) (p:Port) : Decidable (ownsPort C p) := by unfold ownsPort; infer_instance

def portBlock (C:Finset Site) : Finset Port :=
  ((nearFin C).product Finset.univ).filter (ownsPort C)

theorem owns_near {C:Finset Site} {p:Port} (h:ownsPort C p) : p.1∈Near (C:Set Site) := by
  rcases h with h|⟨_,hp,hq⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨dst p,hq,dst_adj p hp⟩

theorem mem_portBlock (C:Finset Site) (p:Port) :
    p∈portBlock C ↔ ownsPort C p := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem_nearFin C p.1).2 (owns_near hp),Finset.mem_univ _⟩,hp⟩

/-- All and only the sites in the closed neighborhood carry this block's ports. -/
theorem neighborhood_ports (C:Finset Site) (x:Site) :
    x∈Near (C:Set Site) ↔ ∃p∈portBlock C,p.1=x := by
  constructor
  · intro hx
    by_cases h:x∈C
    · exact ⟨(x,0),(mem_portBlock C _).2 (Or.inl ⟨h,rfl⟩),rfl⟩
    · obtain ⟨y,hy,ha⟩:=hx.resolve_left h
      obtain ⟨i,hi,he⟩:=adj_dest ha
      exact ⟨(x,i),(mem_portBlock C _).2 (Or.inr ⟨h,hi,he ▸ hy⟩),rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact owns_near ((mem_portBlock C p).1 hp)

theorem block_unique {η:Color} (C D:OpenCluster η) {p:Port}
    (hC:p∈portBlock C.val) (hD:p∈portBlock D.val) : C=D := by
  have hc:ownsPort C.val p:=(mem_portBlock _ _).1 hC
  have hd:ownsPort D.val p:=(mem_portBlock _ _).1 hD
  apply Subtype.ext
  rcases hc with ⟨hc,he⟩|⟨_,he,hc⟩ <;> rcases hd with ⟨hd,hf⟩|⟨_,hf,hd⟩
  · exact cluster_eq_of_meet C.property D.property hc hd
  · contradiction
  · contradiction
  · exact cluster_eq_of_meet C.property D.property hc hd

noncomputable def owner (η:Color) (p:Port) : Option (OpenCluster η) := by
  classical
  exact if h:∃C:OpenCluster η,p∈portBlock C.val then some h.choose else none

theorem owner_iff (η:Color) (p:Port) (C:OpenCluster η) :
    owner η p=some C ↔ p∈portBlock C.val := by
  classical
  unfold owner
  split_ifs with h
  · constructor
    · intro he
      rw [←Option.some.inj he]
      exact h.choose_spec
    · intro hp
      exact congrArg some (block_unique h.choose C h.choose_spec hp)
  · constructor
    · intro he; contradiction
    · intro hp; exact (h ⟨C,hp⟩).elim

noncomputable def interiorFin (C:Finset Site) : Finset Site :=
  ((hull_finite C).subset (show Interior (C:Set Site)⊆Hull (C:Set Site) from fun _ h=>Or.inr h.1)).toFinset

@[simp] theorem mem_interiorFin (C:Finset Site) (x:Site) :
    x∈interiorFin C ↔ x∈Interior (C:Set Site) := by simp [interiorFin]

noncomputable def sourcePorts (C:Finset Site) : Finset Port :=
  (interiorFin C).product Finset.univ

theorem source_rank (η:Color) (C:OpenCluster η) (p:Port)
    (hp:p∈sourcePorts C.val) :
    (owner η p).elim 0 (fun D=>rank D.val)<rank C.val := by
  have hi:p.1∈Interior (C.val:Set Site):= (mem_interiorFin _ _).1 (Finset.mem_product.mp hp).1
  cases h:owner η p with
  | none=>
    have hpos:0<(hull_finite C.val).toFinset.card:=by
      obtain ⟨a,ha⟩:=C.property.1
      exact Finset.card_pos.mpr ⟨a,by simpa using (show a∈Hull (C.val:Set Site) from Or.inl ha)⟩
    exact hpos
  | some D=>
    have hd:p∈portBlock D.val:=(owner_iff η p D).1 h
    exact (interior_owner C.property D.property hi (owns_near ((mem_portBlock _ _).1 hd))).2.1

theorem cluster_rank_pos {η:Color} (C:OpenCluster η) : 0<rank C.val := by
  obtain ⟨a,ha⟩:=C.property.1
  exact Finset.card_pos.mpr ⟨a,by simpa using (show a∈Hull (C.val:Set Site) from Or.inl ha)⟩

/-- Parametrize by arbitrary fixed label-dependent coefficients for now;
the exact residue-seed bank is supplied below. -/
noncomputable def geoSystem (η:Color)
    (c:Finset Site→Bit) (k:Finset Site→Port→Bit) : System Port (OpenCluster η) where
  ports C:=portBlock C.val
  owner:=owner η
  owns:=owner_iff η
  rank C:=rank C.val
  rank_pos:=cluster_rank_pos
  source C:=sourcePorts C.val
  constant C:=c C.val
  coeff C:=k C.val
  lower:=source_rank η

/-- Choose the lexicographically ordered list of cluster vertices.
The relation is transported from the usual linear lex order. -/
def lexLE (x y:Site) : Prop := toLex x≤toLex y
instance : DecidableRel lexLE := fun _ _=>inferInstanceAs (Decidable (_≤_))
instance : IsTrans Site lexLE where trans _ _ _ h h' := le_trans h h'
instance : Std.Antisymm lexLE where antisymm _ _ h h' := toLex.injective (le_antisymm h h')
instance : Std.Total lexLE where total _ _ := le_total _ _

noncomputable def ordered (C:Finset Site) : List Site := C.sort lexLE
@[simp] theorem ordered_length (C:Finset Site) : (ordered C).length=C.card := Finset.length_sort lexLE
@[simp] theorem ordered_nodup (C:Finset Site) : (ordered C).Nodup := Finset.sort_nodup _ _
@[simp] theorem ordered_mem {C:Finset Site} {x:Site} : x∈ordered C ↔ x∈C := Finset.mem_sort lexLE

noncomputable def anchor (C:Finset Site) : Site := (ordered C).headD (0,0)
theorem anchor_mem {C:Finset Site} (h:C.Nonempty) : anchor C∈C := by
  have hn:ordered C≠[]:=by
    intro he
    have hh:=ordered_length C
    rw [he] at hh
    exact h.ne_empty (Finset.card_eq_zero.mp hh.symm)
  unfold anchor
  apply ordered_mem.mp
  cases he:ordered C with
  | nil=>contradiction
  | cons a l=>simp

noncomputable def canonicalPivot (η:Color) (c:Finset Site→Bit) (k:Finset Site→Port→Bit) :
    Pivot (geoSystem η c k) :=
  fun C=>⟨(anchor C.val,0),(mem_portBlock C.val _).2 (Or.inl ⟨anchor_mem C.property.1,rfl⟩)⟩

/-- A complete certified block in opposite separated halfspaces belongs
entirely to one side. -/
theorem complete_side (η:Color) (C:OpenCluster η) (a:Bool) (m:ℤ)
    (h:∀p∈portBlock C.val,p.1∈left a m∪right a m) :
    Near (C.val:Set Site)⊆left a m ∨ Near (C.val:Set Site)⊆right a m := by
  apply connected_side (near_connected C.property.2.1)
  intro x hx
  obtain ⟨p,hp,rfl⟩:=(neighborhood_ports C.val x).1 hx
  exact h p hp

/-- Certification of a cluster only reads markers in its closed neighborhood. -/
theorem cluster_local {η η':Color} {C:Finset Site} (hC:Cluster η C)
    (h:∀x∈Near (C:Set Site),η x=η' x) : Cluster η' C := by
  refine ⟨hC.1,hC.2.1,?_,?_⟩
  · intro x hx
    rw [←h x (Or.inl hx)]
    exact hC.2.2.1 x hx
  · intro x hx y ha hy
    rw [←h y (Or.inr ⟨x,hx,adj_symm ha⟩)]
    exact hC.2.2.2 x hx y ha hy

end Burton
