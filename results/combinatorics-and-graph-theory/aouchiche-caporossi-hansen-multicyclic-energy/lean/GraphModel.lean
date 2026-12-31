import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

open SimpleGraph Finset
namespace ACH

abbrev CVertex := Sum (Fin 3) (Fin 3)
abbrev Vertex (r l : ℕ) := Sum (Fin l) (Fin r × CVertex)

def left0 : CVertex := Sum.inl 0
def right0 : CVertex := Sum.inr 0

def link3 (i j : Fin 3) : Prop := j.val=i.val ∨ j.val=(i.val+1)%3
instance (i j : Fin 3) : Decidable (link3 i j) := by unfold link3; infer_instance

def cycleAdj : CVertex→CVertex→Prop
  | Sum.inl i,Sum.inr j => link3 i j
  | Sum.inr i,Sum.inl j => link3 j i
  | _,_ => False

instance : DecidableRel cycleAdj := by
  intro u v
  cases u <;> cases v <;> unfold cycleAdj <;> infer_instance

def pathAdj {l : ℕ} (u v : Fin l) : Prop :=
  u.val+1=v.val ∨ v.val+1=u.val
instance (l : ℕ) : DecidableRel (@pathAdj l) := by
  intro u v; unfold pathAdj; infer_instance

def cycleGraph : SimpleGraph CVertex where
  Adj := cycleAdj
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u h; cases u <;> exact h⟩

def pathGraph (l : ℕ) : SimpleGraph (Fin l) where
  Adj := pathAdj
  symm := ⟨by intro u v h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by intro u h; unfold pathAdj at h; omega⟩

instance : DecidableRel cycleGraph.Adj := inferInstanceAs (DecidableRel cycleAdj)
instance (l : ℕ) : DecidableRel (pathGraph l).Adj := inferInstanceAs (DecidableRel (@pathAdj l))

def baseAdj {r l : ℕ} : Vertex r l→Vertex r l→Prop
  | Sum.inl u,Sum.inl v => pathAdj u v
  | Sum.inr (i,u),Sum.inr (j,v) => i=j ∧ cycleAdj u v
  | _,_ => False

def chainLinkAdj {r l : ℕ} : Vertex r l→Vertex r l→Prop
  | Sum.inl u,Sum.inr (j,v) => u.val+1=l ∧ j.val=0 ∧ v=right0
  | Sum.inr (j,v),Sum.inl u => u.val+1=l ∧ j.val=0 ∧ v=right0
  | Sum.inr (i,u),Sum.inr (j,v) =>
      (i.val+1=j.val ∧ u=left0 ∧ v=right0) ∨
      (j.val+1=i.val ∧ v=left0 ∧ u=right0)
  | _,_ => False

def chainAdj {r l : ℕ} (u v : Vertex r l) : Prop :=
  baseAdj u v ∨ chainLinkAdj u v

def hubP (r : ℕ) := (r+1)/2
def hubQ (r : ℕ) := r/2

def hubLinkAdj {r l : ℕ} : Vertex r l→Vertex r l→Prop
  | Sum.inl u,Sum.inr (j,v) => v=right0 ∧
      ((u.val=0 ∧ j.val<hubP r) ∨ (u.val+1=l ∧ hubP r≤j.val))
  | Sum.inr (j,v),Sum.inl u => v=right0 ∧
      ((u.val=0 ∧ j.val<hubP r) ∨ (u.val+1=l ∧ hubP r≤j.val))
  | _,_ => False

def hubAdj {r l : ℕ} (u v : Vertex r l) : Prop := baseAdj u v ∨ hubLinkAdj u v

instance (r l : ℕ) : DecidableRel (@baseAdj r l) := by
  intro u v
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩ <;> unfold baseAdj <;> infer_instance

instance (r l : ℕ) : DecidableRel (@chainLinkAdj r l) := by
  intro u v
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩ <;> unfold chainLinkAdj <;> infer_instance

instance (r l : ℕ) : DecidableRel (@hubLinkAdj r l) := by
  intro u v
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩ <;> unfold hubLinkAdj <;> infer_instance

instance (r l : ℕ) : DecidableRel (@chainAdj r l) := by
  intro u v; unfold chainAdj; infer_instance
instance (r l : ℕ) : DecidableRel (@hubAdj r l) := by
  intro u v; unfold hubAdj; infer_instance

theorem base_symm {r l : ℕ} {u v : Vertex r l} (h : baseAdj u v) : baseAdj v u := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · exact h.elim Or.inr Or.inl
  · exact h
  · exact h
  · exact ⟨h.1.symm,(show cycleGraph.Adj u v from h.2).symm⟩

theorem base_loopless {r l : ℕ} (u : Vertex r l) : ¬baseAdj u u := by
  rcases u with u|⟨i,u⟩
  · exact pathGraph l |>.loopless.irrefl u
  · exact fun h => cycleGraph.loopless.irrefl u h.2

theorem chainLink_symm {r l : ℕ} {u v : Vertex r l} (h : chainLinkAdj u v) :
    chainLinkAdj v u := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · exact h
  · exact h
  · exact h
  · exact h.elim Or.inr Or.inl

theorem chainLink_loopless {r l : ℕ} (u : Vertex r l) : ¬chainLinkAdj u u := by
  rcases u with u|⟨i,u⟩
  · exact id
  · intro h
    rcases h with h|h <;> omega

theorem hubLink_symm {r l : ℕ} {u v : Vertex r l} (h : hubLinkAdj u v) :
    hubLinkAdj v u := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩ <;> exact h

theorem hubLink_loopless {r l : ℕ} (u : Vertex r l) : ¬hubLinkAdj u u := by
  rcases u with u|⟨i,u⟩ <;> exact id

/-- The actual graph of r disjoint six-cycles and one l-vertex path. -/
def baseGraph (r l : ℕ) : SimpleGraph (Vertex r l) where
  Adj := baseAdj
  symm := ⟨fun _ _ h => base_symm h⟩
  loopless := ⟨base_loopless⟩

/-- Connected chain: path's last vertex to first cycle's right vertex 0,
then left vertex 0 of each cycle to right vertex 0 of its successor.
The incoming and outgoing vertices of every intermediate cycle differ. -/
def chainGraph (r l : ℕ) : SimpleGraph (Vertex r l) where
  Adj := chainAdj
  symm := ⟨fun _ _ h => h.imp base_symm chainLink_symm⟩
  loopless := ⟨fun u h => h.elim (base_loopless u) (chainLink_loopless u)⟩

/-- Conjectured balanced two-hub graph: first p=ceil(r/2) cycles
attached to the first path vertex, remaining q=floor(r/2) to its
last vertex. All attachments use the chosen right vertex 0. -/
def hubGraph (r l : ℕ) : SimpleGraph (Vertex r l) where
  Adj := hubAdj
  symm := ⟨fun _ _ h => h.imp base_symm hubLink_symm⟩
  loopless := ⟨fun u h => h.elim (base_loopless u) (hubLink_loopless u)⟩

instance (r l : ℕ) : DecidableRel (baseGraph r l).Adj := inferInstanceAs (DecidableRel (@baseAdj r l))
instance (r l : ℕ) : DecidableRel (chainGraph r l).Adj := inferInstanceAs (DecidableRel (@chainAdj r l))
instance (r l : ℕ) : DecidableRel (hubGraph r l).Adj := inferInstanceAs (DecidableRel (@hubAdj r l))

theorem base_le_chain (r l : ℕ) : baseGraph r l≤chainGraph r l :=
  fun _ _ h => Or.inl h

theorem base_le_hub (r l : ℕ) : baseGraph r l≤hubGraph r l :=
  fun _ _ h => Or.inl h

theorem base_chain_disjoint {r l : ℕ} {u v : Vertex r l}
    (h : baseAdj u v) (hh : chainLinkAdj u v) : False := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · exact hh
  · exact h
  · exact h
  · have he := h.1
    subst j
    rcases hh with hh|hh <;> omega

theorem base_hub_disjoint {r l : ℕ} {u v : Vertex r l}
    (h : baseAdj u v) (hh : hubLinkAdj u v) : False := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩ <;> first | exact h | exact hh

theorem vertex_card (r l : ℕ) : Fintype.card (Vertex r l)=l+6*r := by
  simp [Vertex,CVertex,Fintype.card_sum,Fintype.card_prod]
  omega

theorem hub_split (r : ℕ) : hubP r+hubQ r=r := by
  unfold hubP hubQ; omega

/-- Every cycle vertex is reachable from right0 by the five
successive edges of the actual C6. -/
theorem cyc_reachable (v : CVertex) : cycleGraph.Reachable right0 v := by
  have h00 : cycleGraph.Adj right0 (Sum.inl (0:Fin 3)) := by decide
  have h01 : cycleGraph.Adj (Sum.inl (0:Fin 3)) (Sum.inr (1:Fin 3)) := by decide
  have h11 : cycleGraph.Adj (Sum.inr (1:Fin 3)) (Sum.inl (1:Fin 3)) := by decide
  have h12 : cycleGraph.Adj (Sum.inl (1:Fin 3)) (Sum.inr (2:Fin 3)) := by decide
  have h22 : cycleGraph.Adj (Sum.inr (2:Fin 3)) (Sum.inl (2:Fin 3)) := by decide
  rcases v with i|i <;> fin_cases i
  · exact h00.reachable
  · exact h00.reachable.trans (h01.reachable.trans h11.reachable)
  · exact h00.reachable.trans (h01.reachable.trans (h11.reachable.trans
      (h12.reachable.trans h22.reachable)))
  · exact SimpleGraph.Reachable.rfl
  · exact h00.reachable.trans h01.reachable
  · exact h00.reachable.trans (h01.reachable.trans (h11.reachable.trans h12.reachable))

def pathVertex0 (l : ℕ) (hl : 0<l) : Fin l := ⟨0,hl⟩
def pathVertexLast (l : ℕ) (hl : 0<l) : Fin l := ⟨l-1,by omega⟩

theorem path_reachable (l : ℕ) (hl : 0<l) (v : Fin l) :
    (pathGraph l).Reachable (pathVertex0 l hl) v := by
  obtain ⟨j,hj⟩ := v
  induction j with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ j ih =>
    have h0 : j<l := by omega
    have hAdj : (pathGraph l).Adj (⟨j,h0⟩ : Fin l) (⟨j+1,hj⟩ : Fin l) :=
      Or.inl rfl
    exact (ih h0).trans hAdj.reachable

def pathEmbedding (r l : ℕ) : pathGraph l →g baseGraph r l where
  toFun := Sum.inl
  map_rel' := id

def cycleEmbedding (r l : ℕ) (j : Fin r) : cycleGraph →g baseGraph r l where
  toFun := fun v => Sum.inr (j,v)
  map_rel' := fun h => ⟨rfl,h⟩

theorem base_path_reach {r l : ℕ} (hl : 0<l) (v : Fin l) :
    (baseGraph r l).Reachable (Sum.inl (pathVertex0 l hl)) (Sum.inl v) :=
  (path_reachable l hl v).map (pathEmbedding r l)

theorem base_cycle_reach {r l : ℕ} (j : Fin r) (v : CVertex) :
    (baseGraph r l).Reachable (Sum.inr (j,right0)) (Sum.inr (j,v)) :=
  (cyc_reachable v).map (cycleEmbedding r l j)

theorem chain_cycle_root_reach {r l : ℕ} (hl : 0<l) (j : Fin r) :
    (chainGraph r l).Reachable (Sum.inl (pathVertex0 l hl)) (Sum.inr (j,right0)) := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero =>
    have hlink : (chainGraph r l).Adj (Sum.inl (pathVertexLast l hl)) (Sum.inr (⟨0,hj⟩,right0)) :=
      Or.inr ⟨by unfold pathVertexLast; simp; omega,rfl,rfl⟩
    exact ((base_path_reach (r:=r) hl (pathVertexLast l hl)).mono (base_le_chain r l)).trans hlink.reachable
  | succ j ih =>
    let prev : Fin r := ⟨j,by omega⟩
    have hReach := ih prev.isLt
    have hInner := (base_cycle_reach (l:=l) prev left0).mono (base_le_chain r l)
    have hlink : (chainGraph r l).Adj (Sum.inr (prev,left0))
        (Sum.inr ((⟨j+1,hj⟩ : Fin r),right0)) := Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
    exact hReach.trans (hInner.trans hlink.reachable)

theorem chain_connected (r l : ℕ) (hl : 0<l) : (chainGraph r l).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G:=chainGraph r l)).mpr
  refine ⟨Sum.inl (pathVertex0 l hl),?_⟩
  intro v
  rcases v with v|⟨j,v⟩
  · exact (base_path_reach hl v).mono (base_le_chain r l)
  · exact (chain_cycle_root_reach hl j).trans
      ((base_cycle_reach j v).mono (base_le_chain r l))

theorem hub_connected (r l : ℕ) (hl : 0<l) : (hubGraph r l).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G:=hubGraph r l)).mpr
  refine ⟨Sum.inl (pathVertex0 l hl),?_⟩
  intro v
  rcases v with v|⟨j,v⟩
  · exact (base_path_reach hl v).mono (base_le_hub r l)
  · let u : Fin l := if j.val<hubP r then pathVertex0 l hl else pathVertexLast l hl
    have hAdj : (hubGraph r l).Adj (Sum.inl u) (Sum.inr (j,right0)) := by
      right
      change right0=right0 ∧ ((u.val=0 ∧ j.val<hubP r) ∨ (u.val+1=l ∧ hubP r≤j.val))
      unfold u
      split_ifs with h
      · exact ⟨rfl,Or.inl ⟨rfl,h⟩⟩
      · exact ⟨rfl,Or.inr ⟨by unfold pathVertexLast; simp; omega,by omega⟩⟩
    exact ((base_path_reach hl u).mono (base_le_hub r l)).trans
      (hAdj.reachable.trans ((base_cycle_reach j v).mono (base_le_hub r l)))

/-- Concrete 2-colouring: last path vertex and left cycle vertices
have colour zero, right cycle vertices colour one. -/
def chainColor {r l : ℕ} : Vertex r l→Fin 2
  | Sum.inl u => ⟨(l-1-u.val)%2,by omega⟩
  | Sum.inr (_,Sum.inl _) => 0
  | Sum.inr (_,Sum.inr _) => 1

theorem chain_bipartite (r l : ℕ) : (chainGraph r l).IsBipartite := by
  refine ⟨chainColor,?_⟩
  intro u v h
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · rcases h with h|h
    · have h1 := u.isLt
      have h2 := v.isLt
      intro he
      have he' := congrArg Fin.val he
      change (l-1-u.val)%2=(l-1-v.val)%2 at he'
      change u.val+1=v.val ∨ v.val+1=u.val at h
      omega
    · exact False.elim h
  · rcases h with h|h
    · exact False.elim h
    · change u.val+1=l ∧ j.val=0 ∧ v=right0 at h
      obtain ⟨hu,_,rfl⟩ := h
      intro he
      have he' := congrArg Fin.val he
      change (l-1-u.val)%2=1 at he'
      omega
  · rcases h with h|h
    · exact False.elim h
    · change v.val+1=l ∧ i.val=0 ∧ u=right0 at h
      obtain ⟨hv,_,rfl⟩ := h
      intro he
      have he' := congrArg Fin.val he
      change 1=(l-1-v.val)%2 at he'
      omega
  · rcases h with h|h
    · have hh := h.2
      rcases u with u|u <;> rcases v with v|v
      · exact False.elim hh
      · change (0 : Fin 2)≠1; decide
      · change (1 : Fin 2)≠0; decide
      · exact False.elim hh
    · rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
      · change (0 : Fin 2)≠1; decide
      · change (1 : Fin 2)≠0; decide

#print axioms chain_connected
#print axioms hub_connected
#print axioms chain_bipartite
end ACH
