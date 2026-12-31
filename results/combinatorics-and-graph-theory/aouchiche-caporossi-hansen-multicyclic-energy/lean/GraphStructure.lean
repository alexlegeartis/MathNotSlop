import GraphEdges

open SimpleGraph Finset
namespace ACH
noncomputable section

/-- A concrete cover by three vertices proves the actual degree bound. -/
theorem degree_le_of_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x a b c : V)
    (h : ∀ y, G.Adj x y → y=a ∨ y=b ∨ y=c) : G.degree x≤3 := by
  apply le_trans (Finset.card_le_card (s:=G.neighborFinset x) (t:={a,b,c}) ?_) Finset.card_le_three
  intro y hy
  exact by simpa using h y ((G.mem_neighborFinset x y).mp hy)

def prevPath {l : ℕ} (i : Fin l) : Fin l :=
  ⟨i.val-1,by have h:=i.isLt; omega⟩
def nextPath {l : ℕ} (i : Fin l) : Fin l :=
  ⟨min (i.val+1) (l-1),by have h:=i.isLt; omega⟩

def pathExtra {r l : ℕ} (i : Fin l) : Vertex r l :=
  if h : 0<r then Sum.inr (⟨0,h⟩,right0) else Sum.inl i

def leftExtra {r l : ℕ} (j : Fin r) (i : Fin 3) : Vertex r l :=
  if h : j.val+1<r then Sum.inr (⟨j.val+1,h⟩,right0) else Sum.inr (j,Sum.inl i)

theorem link3_steps {i j : Fin 3} (h : link3 i j) :
    j=i ∨ j=i+1 := by
  rcases h with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by simpa [Fin.val_add] using h))

theorem link3_reverse_steps {i j : Fin 3} (h : link3 j i) :
    j=i ∨ j=i-1 := by
  have hh := link3_steps h
  rcases hh with hh|hh
  · exact Or.inl hh.symm
  · subst i; right; fin_cases j <;> decide

theorem chain_degree_le_three (r l : ℕ) (hl : 0<l) (x : Vertex r l) :
    (chainGraph r l).degree x≤3 := by
  rcases x with i|⟨j,i⟩
  · apply degree_le_of_three (chainGraph r l) (Sum.inl i)
      (Sum.inl (prevPath i)) (Sum.inl (nextPath i)) (pathExtra i)
    intro y h
    rcases y with y|⟨k,y⟩
    · have h' : pathAdj i y := h.elim id False.elim
      rcases h' with hh|hh
      · right; left
        congr 1
        apply Fin.ext
        have hy := y.isLt
        simp [nextPath]; omega
      · left
        congr 1
        apply Fin.ext
        simp [prevPath]; omega
    · have h' : i.val+1=l ∧ k.val=0 ∧ y=right0 := h.elim False.elim id
      obtain ⟨_,hk,rfl⟩ := h'
      right; right
      have hr : 0<r := by have hh:=k.isLt; omega
      rw [pathExtra,dif_pos hr]
      exact congrArg Sum.inr (Prod.ext (Fin.ext hk) rfl)
  · rcases i with i|i
    · apply degree_le_of_three (chainGraph r l) (Sum.inr (j,Sum.inl i))
        (Sum.inr (j,Sum.inr i)) (Sum.inr (j,Sum.inr (i+1))) (leftExtra j i)
      intro y h
      rcases y with y|⟨k,y⟩
      · rcases h with h|h
        · exact False.elim h
        · have hh : Sum.inl i=right0 := h.2.2
          exact False.elim (by simp [right0] at hh)
      · rcases h with h|h
        · have he := h.1
          subst k
          have hh := h.2
          rcases y with y|y
          · exact False.elim hh
          · rcases link3_steps hh with he|he
            · subst y; exact Or.inl rfl
            · subst y; exact Or.inr (Or.inl rfl)
        · rcases h with ⟨hk,_,rfl⟩|⟨_,_,hi⟩
          · right; right
            have hh : j.val+1<r := by have hlt:=k.isLt; omega
            rw [leftExtra,dif_pos hh]
            exact congrArg Sum.inr (Prod.ext (Fin.ext hk.symm) rfl)
          · exact False.elim (by simp [right0] at hi)
    · apply degree_le_of_three (chainGraph r l) (Sum.inr (j,Sum.inr i))
        (Sum.inr (j,Sum.inl i)) (Sum.inr (j,Sum.inl (i-1))) (chainStart hl j)
      intro y h
      rcases y with y|⟨k,y⟩
      · have hh : y.val+1=l ∧ j.val=0 ∧ Sum.inr i=right0 := h.elim False.elim id
        right; right
        rw [chainStart,if_pos hh.2.1]
        exact congrArg Sum.inl (Fin.ext (by simp [pathVertexLast]; omega))
      · rcases h with h|h
        · have he := h.1
          subst k
          have hh := h.2
          rcases y with y|y
          · rcases link3_reverse_steps hh with he|he
            · subst y; exact Or.inl rfl
            · subst y; exact Or.inr (Or.inl rfl)
          · exact False.elim hh
        · rcases h with ⟨_,hi,_⟩|⟨hk,rfl,_⟩
          · exact False.elim (by simp [left0] at hi)
          · right; right
            have hn : j.val≠0 := by omega
            rw [chainStart,if_neg hn]
            exact congrArg Sum.inr (Prod.ext (Fin.ext (by simp [prevCycle]; omega)) rfl)

/-- Block labels in the chain: each path vertex is its own block,
then each six-cycle is one successive block. -/
def blockLevel {r l : ℕ} : Vertex r l→ℕ
  | Sum.inl i => i.val
  | Sum.inr (j,_) => l+j.val

def outVertex {r l : ℕ} : Vertex r l→Vertex r l
  | Sum.inl i => Sum.inl i
  | Sum.inr (j,_) => Sum.inr (j,left0)

def inVertex {r l : ℕ} : Vertex r l→Vertex r l
  | Sum.inl i => Sum.inl i
  | Sum.inr (j,_) => Sum.inr (j,right0)

theorem out_same_level {r l : ℕ} {u v : Vertex r l}
    (h : blockLevel u=blockLevel v) : outVertex u=outVertex v := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · exact congrArg Sum.inl (Fin.ext h)
  · have hu := u.isLt
    change u.val=l+j.val at h; omega
  · have hv := v.isLt
    change l+i.val=v.val at h; omega
  · have he : i=j := Fin.ext (by change l+i.val=l+j.val at h; omega)
    subst j; rfl

theorem in_same_level {r l : ℕ} {u v : Vertex r l}
    (h : blockLevel u=blockLevel v) : inVertex u=inVertex v := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · exact congrArg Sum.inl (Fin.ext h)
  · have hu := u.isLt
    change u.val=l+j.val at h; omega
  · have hv := v.isLt
    change l+i.val=v.val at h; omega
  · have he : i=j := Fin.ext (by change l+i.val=l+j.val at h; omega)
    subst j; rfl

/-- Edges advancing to a higher block connect consecutive levels and
must use the unique outgoing and incoming attachment vertices. -/
theorem crossing_adj {r l : ℕ} {u v : Vertex r l}
    (h : (chainGraph r l).Adj u v) (hv : blockLevel u<blockLevel v) :
    blockLevel v=blockLevel u+1 ∧ outVertex u=u ∧ inVertex v=v := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · have hh : pathAdj u v := h.elim id False.elim
    change u.val<v.val at hv
    unfold pathAdj at hh
    exact ⟨by change v.val=u.val+1; omega,rfl,rfl⟩
  · have hh : u.val+1=l ∧ j.val=0 ∧ v=right0 := h.elim False.elim id
    obtain ⟨hu,hj,rfl⟩ := hh
    exact ⟨by change l+j.val=u.val+1; omega,rfl,rfl⟩
  · have hv' := v.isLt
    change l+i.val<v.val at hv
    omega
  · change l+i.val<l+j.val at hv
    rcases h with h|h
    · have he := h.1
      subst j; omega
    · rcases h with ⟨hij,rfl,rfl⟩|⟨hji,_,_⟩
      · exact ⟨by change l+j.val=l+i.val+1; omega,rfl,rfl⟩
      · omega

/-- Exactly one edge crosses each cut between consecutive blocks. -/
theorem crossing_unique {r l : ℕ} {u v a b : Vertex r l} {t : ℕ}
    (h1 : (chainGraph r l).Adj u v) (h2 : (chainGraph r l).Adj a b)
    (hu : blockLevel u≤t) (hv : t<blockLevel v)
    (ha : blockLevel a≤t) (hb : t<blockLevel b) : u=a ∧ v=b := by
  obtain ⟨h1s,h1o,h1i⟩ := crossing_adj h1 (by omega)
  obtain ⟨h2s,h2o,h2i⟩ := crossing_adj h2 (by omega)
  exact ⟨h1o.symm.trans ((out_same_level (by omega)).trans h2o),
    h1i.symm.trans ((in_same_level (by omega)).trans h2i)⟩

theorem walk_preserves_cut {V : Type*} {G : SimpleGraph V} (f : V→ℕ) (t : ℕ)
    (h : ∀ {a b}, G.Adj a b → f a≤t → f b≤t)
    {u v : V} (w : G.Walk u v) (hu : f u≤t) : f v≤t := by
  induction w with
  | nil => exact hu
  | cons hadj w ih => exact ih (h hadj hu)

/-- Every inter-block chain edge really is a bridge in the
SimpleGraph sense: deletion disconnects its endpoints. -/
theorem increasing_edge_bridge {r l : ℕ} {u v : Vertex r l}
    (h : (chainGraph r l).Adj u v) (hv : blockLevel u<blockLevel v) :
    (chainGraph r l).IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  let t := blockLevel u
  have hclosed {a b : Vertex r l}
      (hadj : ((chainGraph r l).deleteEdges {s(u,v)}).Adj a b)
      (ha : blockLevel a≤t) : blockLevel b≤t := by
    by_contra! hb
    obtain ⟨hadj,hnot⟩ := SimpleGraph.deleteEdges_adj.mp hadj
    obtain ⟨rfl,rfl⟩ := crossing_unique h hadj (Nat.le_refl _) hv ha hb
    exact hnot rfl
  have hc := walk_preserves_cut blockLevel t hclosed w (Nat.le_refl _)
  omega

theorem cross_edge_bridge {r l : ℕ} {u v : Vertex r l}
    (h : (chainGraph r l).Adj u v) (hv : blockLevel u≠blockLevel v) :
    (chainGraph r l).IsBridge s(u,v) := by
  by_cases hh : blockLevel u<blockLevel v
  · exact increasing_edge_bridge h hh
  · rw [Sym2.eq_swap]
    exact increasing_edge_bridge h.symm (by omega)

/-- Every edge of any actual simple cycle is confined to a single
block, since genuine bridge edges cannot belong to a cycle. -/
theorem cycle_edge_same_level {r l : ℕ} {u : Vertex r l}
    (p : (chainGraph r l).Walk u u) (hp : p.IsCycle)
    {a b : Vertex r l} (he : s(a,b)∈p.edges) :
    blockLevel a=blockLevel b := by
  by_contra hn
  exact (cross_edge_bridge (p.adj_of_mem_edges he) hn).notMem_edges_of_isCycle hp he

theorem walk_support_constant_level {r l : ℕ} {u v : Vertex r l}
    (p : (chainGraph r l).Walk u v)
    (hh : ∀ {a b : Vertex r l}, s(a,b)∈p.edges → blockLevel a=blockLevel b) :
    ∀ x∈p.support, blockLevel x=blockLevel u := by
  induction p with
  | nil => intro x hx; simp at hx; subst x; rfl
  | @cons u a b hadj q ih =>
    intro x hx
    have ha : blockLevel u=blockLevel a := hh (by simp)
    have hq : ∀ {v w : Vertex r l}, s(v,w)∈q.edges → blockLevel v=blockLevel w :=
      fun h => hh (by simp [h])
    simp only [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl|hx
    · rfl
    · exact (ih hq x hx).trans ha.symm

/-- In particular, every actual simple cycle is confined to one
of the r cycle blocks, never to the path. This is the essential
cactus/bridge decomposition. -/
theorem cycle_confined {r l : ℕ} {u : Vertex r l} (p : (chainGraph r l).Walk u u)
    (hp : p.IsCycle) :
    ∃ j : Fin r, ∀ x∈p.support, ∃ v : CVertex, x=Sum.inr (j,v) := by
  have hh := walk_support_constant_level p (fun {a b} he => cycle_edge_same_level p hp he)
  rcases u with u|⟨j,u⟩
  · exfalso
    cases p with
    | nil => exact hp.not_nil (by simp)
    | @cons _ a _ hadj q =>
      have he := cycle_edge_same_level (Walk.cons hadj q) hp (a:=Sum.inl u) (b:=a) (by simp)
      rcases a with a|⟨j,a⟩
      · have huu : u=a := Fin.ext he
        subst a
        exact hadj.ne rfl
      · have hu := u.isLt
        change u.val=l+j.val at he
        omega
  · refine ⟨j,?_⟩
    intro x hx
    have h := hh x hx
    rcases x with x|⟨i,v⟩
    · have hx' := x.isLt
      change x.val=l+j.val at h
      omega
    · have he : i=j := Fin.ext (by change l+i.val=l+j.val at h; omega)
      subst i
      exact ⟨v,rfl⟩

#print axioms chain_degree_le_three
#print axioms cross_edge_bridge
#print axioms cycle_confined
end
end ACH
