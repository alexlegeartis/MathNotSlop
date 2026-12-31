import GraphStructure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card

open SimpleGraph Finset
namespace ACH
noncomputable section

def blockV {r l : ℕ} (j : Fin r) (v : CVertex) : Vertex r l := Sum.inr (j,v)

theorem blockV_injective {r l : ℕ} (j : Fin r) : Function.Injective (@blockV r l j) :=
  fun x y h => congrArg Prod.snd (Sum.inr.inj h)

theorem chain_same_cycle_adj {r l : ℕ} (j : Fin r) (u v : CVertex) :
    (chainGraph r l).Adj (blockV j u) (blockV j v) ↔ cycleAdj u v := by
  change (j=j ∧ cycleAdj u v) ∨
    ((j.val+1=j.val ∧ u=left0 ∧ v=right0) ∨
      (j.val+1=j.val ∧ v=left0 ∧ u=right0)) ↔ cycleAdj u v
  simp

/-- Precisely the two internal neighbours of any vertex of a C6
block, expressed on the actual chain vertex type. -/
def internalNeighbors {r l : ℕ} (j : Fin r) : CVertex→Set (Vertex r l)
  | Sum.inl i => {blockV j (Sum.inr i),blockV j (Sum.inr (i+1))}
  | Sum.inr i => {blockV j (Sum.inl i),blockV j (Sum.inl (i-1))}

theorem internalNeighbors_card {r l : ℕ} (j : Fin r) (u : CVertex) :
    (@internalNeighbors r l j u).ncard=2 := by
  rcases u with i|i
  · apply Set.ncard_pair
    intro h
    exact next_fin3_ne i (Sum.inr.inj (blockV_injective j h)).symm
  · apply Set.ncard_pair
    intro h
    have hh := Sum.inl.inj (blockV_injective j h)
    fin_cases i <;> exact (by decide : _≠_) hh

theorem internalNeighbor_mem {r l : ℕ} (j : Fin r) {u v : CVertex}
    (h : cycleAdj u v) : @blockV r l j v∈internalNeighbors j u := by
  rcases u with u|u <;> rcases v with v|v
  · exact False.elim h
  · rcases link3_steps h with rfl|rfl <;> simp [internalNeighbors]
  · rcases link3_reverse_steps h with rfl|rfl <;> simp [internalNeighbors]
  · exact False.elim h

/-- At every visited cycle vertex, the actual cycle walk has exactly
two neighbours (Mathlib theorem); confinement makes those exactly
the two internal C6 neighbours. Thus a cycle cannot omit any edge
of its block. -/
theorem cycle_neighbors_exact {r l : ℕ} {u : Vertex r l}
    (p : (chainGraph r l).Walk u u) (hp : p.IsCycle)
    (j : Fin r) (hconf : ∀ x∈p.support,∃ v : CVertex,x=blockV j v)
    (v : CVertex) (hv : blockV j v∈p.support) :
    p.toSubgraph.neighborSet (blockV j v)=internalNeighbors j v := by
  have hc := hp.ncard_neighborSet_toSubgraph_eq_two hv
  have ht := internalNeighbors_card (l:=l) j v
  apply Set.eq_of_subset_of_ncard_le _ (by rw [hc,ht])
  intro y hy
  have hadj : p.toSubgraph.Adj (blockV j v) y := hy
  have hyv : y∈p.support :=
    p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hadj.symm)
  obtain ⟨w,rfl⟩ := hconf y hyv
  exact internalNeighbor_mem j ((chain_same_cycle_adj j v w).mp (p.toSubgraph.adj_sub hadj))

theorem cycle_step_in_support {r l : ℕ} {u : Vertex r l}
    (p : (chainGraph r l).Walk u u) (hp : p.IsCycle)
    (j : Fin r) (hconf : ∀ x∈p.support,∃ v : CVertex,x=blockV j v)
    {v w : CVertex} (hv : blockV j v∈p.support) (hadj : cycleAdj v w) :
    p.toSubgraph.Adj (blockV j v) (blockV j w) := by
  change blockV j w∈p.toSubgraph.neighborSet (blockV j v)
  rw [cycle_neighbors_exact p hp j hconf v hv]
  exact internalNeighbor_mem j hadj

theorem cycle_walk_appears {r l : ℕ} {u : Vertex r l}
    (p : (chainGraph r l).Walk u u) (hp : p.IsCycle)
    (j : Fin r) (hconf : ∀ x∈p.support,∃ v : CVertex,x=blockV j v)
    {v w : CVertex} (q : cycleGraph.Walk v w) (hv : blockV j v∈p.support) :
    blockV j w∈p.support := by
  induction q with
  | nil => exact hv
  | @cons v a b hadj q ih =>
    have h := cycle_step_in_support p hp j hconf hv hadj
    exact ih (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h.symm))

/-- Every cycle confined to block j visits ALL its six vertices. -/
theorem cycle_support_whole_block {r l : ℕ} {u : Vertex r l}
    (p : (chainGraph r l).Walk u u) (hp : p.IsCycle)
    (j : Fin r) (hconf : ∀ x∈p.support,∃ v : CVertex,x=blockV j v) :
    ∀ v : CVertex, blockV j v∈p.support := by
  obtain ⟨v0,hv0⟩ := hconf u p.start_mem_support
  have hr : blockV j v0∈p.support := hv0 ▸ p.start_mem_support
  intro v
  obtain ⟨q⟩ := (cyc_reachable v0).symm.trans (cyc_reachable v)
  exact cycle_walk_appears p hp j hconf q hr

/-- All six undirected cycle edges belonging to block j. -/
def blockCycleEdges {r l : ℕ} (j : Fin r) : Set (Sym2 (Vertex r l)) :=
  {e | ∃ v w : CVertex,cycleAdj v w ∧ e=s(blockV j v,blockV j w)}

/-- Geometric cycles are identified by their undirected edge sets
(independent of basepoint and orientation). -/
def walkEdgeSet {r l : ℕ} {u : Vertex r l} (p : (chainGraph r l).Walk u u) :
    Set (Sym2 (Vertex r l)) := {e | e∈p.edges}

/-- Every actual simple cycle uses exactly the whole designated C6
edge set of its block. -/
theorem cycle_edges_whole_block {r l : ℕ} {u : Vertex r l}
    (p : (chainGraph r l).Walk u u) (hp : p.IsCycle)
    (j : Fin r) (hconf : ∀ x∈p.support,∃ v : CVertex,x=blockV j v) :
    walkEdgeSet p=blockCycleEdges j := by
  ext e
  constructor
  · intro he
    change e∈p.edges at he
    obtain ⟨a,b⟩ := e
    have hsub : p.toSubgraph.Adj a b := Walk.adj_toSubgraph_iff_mem_edges.mpr he
    have ha := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hsub)
    have hb := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hsub.symm)
    obtain ⟨v,rfl⟩ := hconf a ha
    obtain ⟨w,rfl⟩ := hconf b hb
    exact ⟨v,w,(chain_same_cycle_adj j v w).mp (p.toSubgraph.adj_sub hsub),rfl⟩
  · rintro ⟨v,w,hadj,rfl⟩
    exact Walk.adj_toSubgraph_iff_mem_edges.mp
      (cycle_step_in_support p hp j hconf (cycle_support_whole_block p hp j hconf v) hadj)

theorem every_cycle_is_block {r l : ℕ} {u : Vertex r l}
    (p : (chainGraph r l).Walk u u) (hp : p.IsCycle) :
    ∃ j : Fin r, walkEdgeSet p=blockCycleEdges j := by
  obtain ⟨j,hj⟩ := cycle_confined p hp
  exact ⟨j,cycle_edges_whole_block p hp j hj⟩

/-- The actual closed six-edge walk on the C6 block. -/
def localCycleWalk : cycleGraph.Walk right0 right0 :=
  Walk.cons (show cycleGraph.Adj right0 (Sum.inl (0:Fin 3)) by decide)
  (Walk.cons (show cycleGraph.Adj (Sum.inl (0:Fin 3)) (Sum.inr (1:Fin 3)) by decide)
  (Walk.cons (show cycleGraph.Adj (Sum.inr (1:Fin 3)) (Sum.inl (1:Fin 3)) by decide)
  (Walk.cons (show cycleGraph.Adj (Sum.inl (1:Fin 3)) (Sum.inr (2:Fin 3)) by decide)
  (Walk.cons (show cycleGraph.Adj (Sum.inr (2:Fin 3)) (Sum.inl (2:Fin 3)) by decide)
  (Walk.cons (show cycleGraph.Adj (Sum.inl (2:Fin 3)) right0 by decide) Walk.nil)))))

theorem localCycleWalk_isCycle : localCycleWalk.IsCycle := by
  rw [Walk.isCycle_def,Walk.isTrail_def]
  refine ⟨?_,?_,?_⟩
  · change List.Nodup [s(right0,Sum.inl (0:Fin 3)),s(Sum.inl (0:Fin 3),Sum.inr (1:Fin 3)),
      s(Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)),s(Sum.inl (1:Fin 3),Sum.inr (2:Fin 3)),
      s(Sum.inr (2:Fin 3),Sum.inl (2:Fin 3)),s(Sum.inl (2:Fin 3),right0)]
    decide
  · intro h
    have he := congrArg Walk.length h
    change 6=0 at he; omega
  · change List.Nodup ([Sum.inl (0:Fin 3),Sum.inr (1:Fin 3),Sum.inl (1:Fin 3),
      Sum.inr (2:Fin 3),Sum.inl (2:Fin 3),right0] : List CVertex)
    decide

def localCycleInChain {r l : ℕ} (j : Fin r) :
    (chainGraph r l).Walk (blockV j right0) (blockV j right0) :=
  (localCycleWalk.map (cycleEmbedding r l j)).mapLe (base_le_chain r l)

theorem localCycleInChain_isCycle {r l : ℕ} (j : Fin r) :
    (@localCycleInChain r l j).IsCycle :=
  (localCycleWalk_isCycle.map (blockV_injective j)).mapLe (base_le_chain r l)

theorem blockCycleEdges_realized {r l : ℕ} (j : Fin r) :
    walkEdgeSet (@localCycleInChain r l j)=blockCycleEdges j := by
  let p := @localCycleInChain r l j
  have hp := localCycleInChain_isCycle (l:=l) j
  obtain ⟨k,hk⟩ := cycle_confined p hp
  obtain ⟨v,hv⟩ := hk (blockV j right0) p.start_mem_support
  have he : j=k := congrArg Prod.fst (Sum.inr.inj hv)
  subst k
  exact cycle_edges_whole_block p hp j hk

theorem blockCycleEdges_injective (r l : ℕ) :
    Function.Injective (@blockCycleEdges r l) := by
  intro i j h
  have hadj : cycleAdj left0 right0 := by decide
  have hm : s(blockV i left0,blockV i right0)∈@blockCycleEdges r l i :=
    ⟨left0,right0,hadj,rfl⟩
  rw [h] at hm
  obtain ⟨v,w,_,he⟩ := hm
  rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
  all_goals exact congrArg Prod.fst (Sum.inr.inj h1)

/-- The type of distinct geometric simple cycles of the actual graph. -/
def CycleSets (r l : ℕ) :=
  { S : Set (Sym2 (Vertex r l)) //
    ∃ (u : Vertex r l) (p : (chainGraph r l).Walk u u),p.IsCycle ∧ walkEdgeSet p=S }

def blockCycleToSet (r l : ℕ) (j : Fin r) : CycleSets r l :=
  ⟨blockCycleEdges j,blockV j right0,localCycleInChain j,
    localCycleInChain_isCycle j,blockCycleEdges_realized j⟩

theorem blockCycleToSet_bijective (r l : ℕ) :
    Function.Bijective (blockCycleToSet r l) := by
  constructor
  · intro i j h
    exact blockCycleEdges_injective r l (congrArg Subtype.val h)
  · rintro ⟨S,u,p,hp,hS⟩
    obtain ⟨j,hj⟩ := every_cycle_is_block p hp
    exact ⟨j,Subtype.ext (hj.symm.trans hS)⟩

/-- Exactly r geometric simple cycles, without counting rotations
or reversals as distinct cycles. -/
theorem chain_exact_cycle_count (r l : ℕ) : Nat.card (CycleSets r l)=r := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (blockCycleToSet_bijective r l))]
  simp

/-- Stronger than the usual cactus condition: distinct geometric
cycles have disjoint vertex supports. -/
theorem chain_distinct_cycles_disjoint {r l : ℕ} {u v : Vertex r l}
    (p : (chainGraph r l).Walk u u) (q : (chainGraph r l).Walk v v)
    (hp : p.IsCycle) (hq : q.IsCycle) (hn : walkEdgeSet p≠walkEdgeSet q) :
    Disjoint {x | x∈p.support} {x | x∈q.support} := by
  obtain ⟨i,hi⟩ := cycle_confined p hp
  obtain ⟨j,hj⟩ := cycle_confined q hq
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha⟩ := hi x hx
  obtain ⟨b,hb⟩ := hj x hy
  have he : i=j := congrArg Prod.fst (Sum.inr.inj (ha.symm.trans hb))
  subst j
  exact hn ((cycle_edges_whole_block p hp i hi).trans (cycle_edges_whole_block q hq i hj).symm)

/-- Degree 3 is actually attained for any nonempty cycle chain joined
to a nonempty path. -/
theorem chain_degree_three_attained (r l : ℕ) (hr : 0<r) (hl : 0<l) :
    ∃ v : Vertex r l,(chainGraph r l).degree v=3 := by
  let j : Fin r := ⟨0,hr⟩
  let v : Vertex r l := blockV j right0
  let a : Vertex r l := blockV j (Sum.inl (0:Fin 3))
  let b : Vertex r l := blockV j (Sum.inl (2:Fin 3))
  let c : Vertex r l := Sum.inl (pathVertexLast l hl)
  have h1 : (chainGraph r l).Adj v a := (chain_same_cycle_adj j _ _).mpr (by decide)
  have h2 : (chainGraph r l).Adj v b := (chain_same_cycle_adj j _ _).mpr (by decide)
  have h3 : (chainGraph r l).Adj v c :=
    Or.inr ⟨by change l-1+1=l; omega,rfl,rfl⟩
  have hab : a≠b := by
    intro h
    have hh := blockV_injective j h
    have he : (0:Fin 3)=2 := Sum.inl.inj hh
    exact (by decide : (0:Fin 3)≠2) he
  have hac : a≠c := by simp [a,c,blockV]
  have hbc : b≠c := by simp [b,c,blockV]
  have hcard : ({a,b,c}:Finset (Vertex r l)).card=3 := by simp [hab,hac,hbc]
  have hsub : ({a,b,c}:Finset (Vertex r l))⊆(chainGraph r l).neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;>
      exact ((chainGraph r l).mem_neighborFinset v _).mpr (by assumption)
  have hdeg := Finset.card_le_card hsub
  rw [hcard] at hdeg
  exact ⟨v,le_antisymm (chain_degree_le_three r l hl v) hdeg⟩

#print axioms cycle_edges_whole_block
#print axioms chain_exact_cycle_count
#print axioms chain_distinct_cycles_disjoint
#print axioms chain_degree_three_attained
end
end ACH
