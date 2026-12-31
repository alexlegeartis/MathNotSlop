import GraphModel

open SimpleGraph Finset
namespace ACH
noncomputable section

/-- Each edge is oriented by increasing block order, and inside a cycle
by left-to-right orientation. The code counts l−1 path edges, 6r
cycle edges and r added bridge edges. -/
abbrev EdgeCode (r l : ℕ) := Sum (Fin (l-1)) (Sum (Fin r × Fin 3 × Bool) (Fin r))

def pathStart {l : ℕ} (i : Fin (l-1)) : Fin l := ⟨i.val,by have h:=i.isLt; omega⟩
def pathEnd {l : ℕ} (i : Fin (l-1)) : Fin l := ⟨i.val+1,by have h:=i.isLt; omega⟩

def prevCycle {r : ℕ} (j : Fin r) : Fin r := ⟨j.val-1,by have h:=j.isLt; omega⟩

def chainStart {r l : ℕ} (hl : 0<l) (j : Fin r) : Vertex r l :=
  if j.val=0 then Sum.inl (pathVertexLast l hl)
  else Sum.inr (prevCycle j,left0)

def hubStart {r l : ℕ} (hl : 0<l) (j : Fin r) : Vertex r l :=
  if j.val<hubP r then Sum.inl (pathVertex0 l hl)
  else Sum.inl (pathVertexLast l hl)

def edgeFirst {r l : ℕ} (chain : Bool) (hl : 0<l) : EdgeCode r l→Vertex r l
  | Sum.inl i => Sum.inl (pathStart i)
  | Sum.inr (Sum.inl (j,i,_)) => Sum.inr (j,Sum.inl i)
  | Sum.inr (Sum.inr j) => if chain then chainStart hl j else hubStart hl j

def edgeLast {r l : ℕ} : EdgeCode r l→Vertex r l
  | Sum.inl i => Sum.inl (pathEnd i)
  | Sum.inr (Sum.inl (j,i,b)) => Sum.inr (j,Sum.inr (if b then i+1 else i))
  | Sum.inr (Sum.inr j) => Sum.inr (j,right0)

def graphChoice (chain : Bool) (r l : ℕ) : SimpleGraph (Vertex r l) :=
  if chain then chainGraph r l else hubGraph r l

def vertexOrder {r l : ℕ} : Vertex r l→ℕ
  | Sum.inl i => i.val
  | Sum.inr (j,Sum.inl i) => l+6*j.val+i.val
  | Sum.inr (j,Sum.inr i) => l+6*j.val+3+i.val

theorem edge_order {r l : ℕ} (chain : Bool) (hl : 0<l) (c : EdgeCode r l) :
    vertexOrder (edgeFirst chain hl c)<vertexOrder (edgeLast c) := by
  rcases c with i|⟨j,i,b⟩|j
  · simp [edgeFirst,edgeLast,vertexOrder,pathStart,pathEnd]
  · have hi := i.isLt
    have h' := (i+1).isLt
    cases b <;> simp [edgeFirst,edgeLast,vertexOrder] <;> omega
  · cases chain
    · change vertexOrder (hubStart hl j)<vertexOrder (Sum.inr (j,right0))
      unfold hubStart
      split_ifs with h
      all_goals simp [vertexOrder,pathVertex0,pathVertexLast,right0] <;> omega
    · change vertexOrder (chainStart hl j)<vertexOrder (Sum.inr (j,right0))
      unfold chainStart
      split_ifs with h
      all_goals simp [vertexOrder,pathVertexLast,prevCycle,left0,right0] <;> omega

theorem edge_code_adj {r l : ℕ} (chain : Bool) (hl : 0<l) (c : EdgeCode r l) :
    (graphChoice chain r l).Adj (edgeFirst chain hl c) (edgeLast c) := by
  rcases c with i|⟨j,i,b⟩|j
  · have h : baseAdj (Sum.inl (pathStart i) : Vertex r l) (Sum.inl (pathEnd i)) :=
      Or.inl rfl
    cases chain <;> exact Or.inl h
  · have h : baseAdj (Sum.inr (j,Sum.inl i) : Vertex r l)
        (Sum.inr (j,Sum.inr (if b then i+1 else i))) := by
      refine ⟨rfl,?_⟩
      change link3 i (if b then i+1 else i)
      cases b
      · exact Or.inl rfl
      · right
        simp [Fin.val_add]
    cases chain <;> exact Or.inl h
  · cases chain
    · right
      change hubLinkAdj (hubStart hl j) (Sum.inr (j,right0))
      unfold hubStart
      split_ifs with h
      · exact ⟨rfl,Or.inl ⟨rfl,h⟩⟩
      · exact ⟨rfl,Or.inr ⟨by simp [pathVertexLast]; omega,by omega⟩⟩
    · right
      change chainLinkAdj (chainStart hl j) (Sum.inr (j,right0))
      unfold chainStart
      split_ifs with h
      · exact ⟨by simp [pathVertexLast]; omega,h,rfl⟩
      · exact Or.inl ⟨by simp [prevCycle]; omega,rfl,rfl⟩

theorem next_fin3_ne (i : Fin 3) : i+1≠i := by fin_cases i <;> decide

/-- Injectivity of the oriented edge enumeration. -/
theorem code_pair_injective {r l : ℕ} (chain : Bool) (hl : 0<l) :
    Function.Injective (fun c : EdgeCode r l => (edgeFirst chain hl c,edgeLast c)) := by
  intro c d h
  have hf : edgeFirst chain hl c=edgeFirst chain hl d := congrArg Prod.fst h
  have hs : edgeLast c=edgeLast d := congrArg Prod.snd h
  rcases c with i|⟨j,i,b⟩|j <;> rcases d with t|⟨k,t,d⟩|k
  · have he : i.val=t.val := by
      have hh := Sum.inl.inj hf
      exact congrArg (fun x : Fin l => x.val) hh
    exact congrArg Sum.inl (Fin.ext he)
  · simp [edgeLast] at hs
  · simp [edgeLast] at hs
  · simp [edgeLast] at hs
  · have hf' := Sum.inr.inj hf
    have hc : j=k := congrArg Prod.fst hf'
    have hidx : i=t := Sum.inl.inj (congrArg Prod.snd hf')
    subst k; subst t
    have hs' := Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj hs))
    change (if b then i+1 else i)=(if d then i+1 else i) at hs'
    cases b <;> cases d <;> try rfl
    · exact False.elim (next_fin3_ne i hs'.symm)
    · exact False.elim (next_fin3_ne i hs')
  · have hc : j=k := congrArg Prod.fst (Sum.inr.inj hs)
    subst k
    cases chain
    · change Sum.inr (j,Sum.inl i)=hubStart hl j at hf
      unfold hubStart at hf
      split_ifs at hf
    · change Sum.inr (j,Sum.inl i)=chainStart hl j at hf
      unfold chainStart at hf
      by_cases he : j.val=0
      · simp [he] at hf
      · rw [if_neg he] at hf
        have ht := congrArg (fun x : Fin r => x.val) (congrArg Prod.fst (Sum.inr.inj hf))
        change j.val=j.val-1 at ht
        omega
  · simp [edgeLast] at hs
  · have hc : j=k := congrArg Prod.fst (Sum.inr.inj hs)
    subst k
    cases chain
    · change hubStart hl j=Sum.inr (j,Sum.inl t) at hf
      unfold hubStart at hf
      split_ifs at hf
    · change chainStart hl j=Sum.inr (j,Sum.inl t) at hf
      unfold chainStart at hf
      by_cases he : j.val=0
      · simp [he] at hf
      · rw [if_neg he] at hf
        have ht := congrArg (fun x : Fin r => x.val) (congrArg Prod.fst (Sum.inr.inj hf))
        change j.val-1=j.val at ht
        omega
  · have hc : j=k := congrArg Prod.fst (Sum.inr.inj hs)
    subst k; rfl

theorem edge_code_injective {r l : ℕ} (chain : Bool) (hl : 0<l) :
    Function.Injective (fun c : EdgeCode r l => s(edgeFirst chain hl c,edgeLast c)) := by
  intro c d h
  rcases Sym2.eq_iff.mp h with ⟨hf,hs⟩|⟨hf,hs⟩
  · exact code_pair_injective chain hl (Prod.ext hf hs)
  · have h1 := edge_order chain hl c
    have h2 := edge_order chain hl d
    rw [hf,hs] at h1
    omega

/-- Cover all base graph edges by the path or cycle codes. -/
theorem base_code_cover {r l : ℕ} (chain : Bool) (hl : 0<l)
    {u v : Vertex r l} (h : baseAdj u v) :
    ∃ c : EdgeCode r l, s(edgeFirst chain hl c,edgeLast c)=s(u,v) := by
  rcases u with u|⟨j,u⟩ <;> rcases v with v|⟨k,v⟩
  · change u.val+1=v.val ∨ v.val+1=u.val at h
    rcases h with h|h
    · let i : Fin (l-1) := ⟨u.val,by have hv:=v.isLt; omega⟩
      refine ⟨Sum.inl i,Sym2.eq_iff.mpr (Or.inl ⟨?_,?_⟩)⟩
      · exact congrArg Sum.inl (Fin.ext rfl)
      · exact congrArg Sum.inl (Fin.ext h)
    · let i : Fin (l-1) := ⟨v.val,by have hu:=u.isLt; omega⟩
      refine ⟨Sum.inl i,Sym2.eq_iff.mpr (Or.inr ⟨?_,?_⟩)⟩
      · exact congrArg Sum.inl (Fin.ext rfl)
      · exact congrArg Sum.inl (Fin.ext h)
  · exact False.elim h
  · exact False.elim h
  · have he := h.1
    subst k
    have hc := h.2
    rcases u with u|u <;> rcases v with v|v
    · exact False.elim hc
    · rcases hc with h0|h1
      · have he : v=u := Fin.ext h0
        subst v
        exact ⟨Sum.inr (Sum.inl (j,u,false)),rfl⟩
      · have he : v=u+1 := Fin.ext (by simpa [Fin.val_add] using h1)
        subst v
        exact ⟨Sum.inr (Sum.inl (j,u,true)),rfl⟩
    · rcases hc with h0|h1
      · have he : u=v := Fin.ext h0
        subst u
        exact ⟨Sum.inr (Sum.inl (j,v,false)),Sym2.eq_swap⟩
      · have he : u=v+1 := Fin.ext (by simpa [Fin.val_add] using h1)
        subst u
        exact ⟨Sum.inr (Sum.inl (j,v,true)),Sym2.eq_swap⟩
    · exact False.elim hc

theorem chainLink_code_cover {r l : ℕ} (hl : 0<l)
    {u v : Vertex r l} (h : chainLinkAdj u v) :
    ∃ c : EdgeCode r l, s(edgeFirst true hl c,edgeLast c)=s(u,v) := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · exact False.elim h
  · obtain ⟨hu,hj,rfl⟩ := h
    refine ⟨Sum.inr (Sum.inr j),?_⟩
    have he : pathVertexLast l hl=u := Fin.ext (by simp [pathVertexLast]; omega)
    simp [edgeFirst,edgeLast,chainStart,hj,he]
  · obtain ⟨hv,hi,rfl⟩ := h
    refine ⟨Sum.inr (Sum.inr i),?_⟩
    have he : pathVertexLast l hl=v := Fin.ext (by simp [pathVertexLast]; omega)
    simp [edgeFirst,edgeLast,chainStart,hi,he,Sym2.eq_swap]
  · rcases h with ⟨hij,rfl,rfl⟩|⟨hji,rfl,rfl⟩
    · refine ⟨Sum.inr (Sum.inr j),?_⟩
      have hn : j.val≠0 := by omega
      have he : prevCycle j=i := Fin.ext (by simp [prevCycle]; omega)
      simp [edgeFirst,edgeLast,chainStart,hn,he]
    · refine ⟨Sum.inr (Sum.inr i),?_⟩
      have hn : i.val≠0 := by omega
      have he : prevCycle i=j := Fin.ext (by simp [prevCycle]; omega)
      simp [edgeFirst,edgeLast,chainStart,hn,he,Sym2.eq_swap]

theorem hubLink_code_cover {r l : ℕ} (hl : 0<l)
    {u v : Vertex r l} (h : hubLinkAdj u v) :
    ∃ c : EdgeCode r l, s(edgeFirst false hl c,edgeLast c)=s(u,v) := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · exact False.elim h
  · obtain ⟨rfl,hh⟩ := h
    refine ⟨Sum.inr (Sum.inr j),?_⟩
    rcases hh with ⟨hu,hj⟩|⟨hu,hj⟩
    · have he : pathVertex0 l hl=u := Fin.ext (by simp [pathVertex0,hu])
      simp [edgeFirst,edgeLast,hubStart,hj,he]
    · have he : pathVertexLast l hl=u := Fin.ext (by simp [pathVertexLast]; omega)
      simp [edgeFirst,edgeLast,hubStart,show ¬j.val<hubP r by omega,he]
  · obtain ⟨rfl,hh⟩ := h
    refine ⟨Sum.inr (Sum.inr i),?_⟩
    rcases hh with ⟨hv,hi⟩|⟨hv,hi⟩
    · have he : pathVertex0 l hl=v := Fin.ext (by simp [pathVertex0,hv])
      simp [edgeFirst,edgeLast,hubStart,hi,he,Sym2.eq_swap]
    · have he : pathVertexLast l hl=v := Fin.ext (by simp [pathVertexLast]; omega)
      simp [edgeFirst,edgeLast,hubStart,show ¬i.val<hubP r by omega,he,Sym2.eq_swap]
  · exact False.elim h

theorem code_cover {r l : ℕ} (chain : Bool) (hl : 0<l)
    {u v : Vertex r l} (h : (graphChoice chain r l).Adj u v) :
    ∃ c : EdgeCode r l, s(edgeFirst chain hl c,edgeLast c)=s(u,v) := by
  cases chain
  · change hubAdj u v at h
    exact h.elim (base_code_cover false hl) (hubLink_code_cover hl)
  · change chainAdj u v at h
    exact h.elim (base_code_cover true hl) (chainLink_code_cover hl)

def codeToEdge {r l : ℕ} (chain : Bool) (hl : 0<l) :
    EdgeCode r l→(graphChoice chain r l).edgeSet :=
  fun c => ⟨s(edgeFirst chain hl c,edgeLast c),edge_code_adj chain hl c⟩

theorem codeToEdge_bijective {r l : ℕ} (chain : Bool) (hl : 0<l) :
    Function.Bijective (codeToEdge chain hl : EdgeCode r l→_) := by
  constructor
  · intro c d h
    exact edge_code_injective chain hl (congrArg Subtype.val h)
  · rintro ⟨e,he⟩
    obtain ⟨u,v⟩ := e
    obtain ⟨c,hc⟩ := code_cover chain hl he
    exact ⟨c,Subtype.ext hc⟩

/-- The actual edge count for each of the two specific connected
graphs: path l−1 plus 6r cycle edges plus r bridges. -/
theorem graph_edge_card (chain : Bool) (r l : ℕ) (hl : 0<l) :
    Nat.card (graphChoice chain r l).edgeSet=l-1+7*r := by
  have he := Nat.card_congr (Equiv.ofBijective _ (codeToEdge_bijective chain hl (r:=r)))
  rw [← he,Nat.card_eq_fintype_card]
  simp [EdgeCode,Fintype.card_sum,Fintype.card_prod]
  omega

theorem chain_edge_card (r l : ℕ) (hl : 0<l) :
    Fintype.card (chainGraph r l).edgeSet=l-1+7*r := by
  rw [← Nat.card_eq_fintype_card]
  exact graph_edge_card true r l hl

theorem hub_edge_card (r l : ℕ) (hl : 0<l) :
    Fintype.card (hubGraph r l).edgeSet=l-1+7*r := by
  rw [← Nat.card_eq_fintype_card]
  exact graph_edge_card false r l hl

#print axioms edge_code_injective
#print axioms codeToEdge_bijective
#print axioms chain_edge_card
#print axioms hub_edge_card
end
end ACH
