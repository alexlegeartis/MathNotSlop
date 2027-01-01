import Connectivity
import Domination
namespace Graffiti247
noncomputable section

lemma connected_from_empty {A:Type*} [DecidableEq A] (G:SimpleGraph A)
    (H:(remaining G ∅).Connected) : G.Connected := by
  obtain ⟨v,hv⟩:=((SimpleGraph.connected_iff_exists_forall_reachable _).mp H)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨v.val,fun w=>?_⟩
  let w' : {v:A // v∉(∅:Finset A)}:=⟨w,by simp⟩
  let f : remaining G ∅ →g G := {toFun:=Subtype.val,map_rel':=fun h=>h}
  exact (hv w').map f

lemma vertexConnected_connected {A:Type*} [Fintype A] [DecidableEq A]
    {G:SimpleGraph A} {s:ℕ} (h:VertexConnected G s) (hs:0<s) : G.Connected :=
  connected_from_empty G (h.2 ∅ (by simpa using hs))

variable {b n s:ℕ} (M:Model n s)

/-- All surviving vertices after deleting the hub set belong to blocks. -/
lemma block_after_hubs (v: {a:V b n s // a∉hubSet b n s}) : ∃ i:Fin b,∃ x:Fin n,v.val=.inr (i,x) := by
  rcases v with ⟨v,hv⟩
  cases v with
  | inl j => exact (hv (hub_in j)).elim
  | inr v => exact ⟨v.1,v.2,rfl⟩
lemma block_not_hub (i:Fin b) (x:Fin n) : (Sum.inr (i,x):V b n s)∉hubSet b n s := by
  intro h; obtain ⟨j,_,hj⟩:=Finset.mem_map.mp h; exact Sum.inl_ne_inr hj

lemma tag_preserved {v w:{a:V b n s // a∉hubSet b n s}} (h:(remaining (M.graph b) (hubSet b n s)).Adj v w) : tag v.val=tag w.val := by
  obtain ⟨i,x,hi⟩:=block_after_hubs v
  obtain ⟨j,y,hj⟩:=block_after_hubs w
  change (M.graph b).Adj v.val w.val at h
  rw [hi,hj] at h ⊢
  exact congrArg some ((M.adj_blocks i j x y).1 h).1
lemma tag_preserved_reachable {v w:{a:V b n s // a∉hubSet b n s}} (h:(remaining (M.graph b) (hubSet b n s)).Reachable v w) : tag v.val=tag w.val := by
  have H:=((SimpleGraph.reachable_iff_reflTransGen _ _).mp h)
  clear h
  induction H with
  | refl => rfl
  | tail h1 h2 ih => exact ih.trans (tag_preserved M h2)

/-- Deleting the s hubs disconnects the graph whenever there are at least
two nonempty blocks. Together with high_vertex_connected this gives exact
connectivity for the second family. -/
theorem hubs_disconnect (hb:2≤b) (hn:0<n) : ¬(remaining (M.graph b) (hubSet b n s)).Connected := by
  intro H
  let i:Fin b:=⟨0,by omega⟩
  let j:Fin b:=⟨1,by omega⟩
  let x:Fin n:=⟨0,hn⟩
  let v : {a:V b n s // a∉hubSet b n s}:=⟨.inr (i,x),block_not_hub i x⟩
  let w : {a:V b n s // a∉hubSet b n s}:=⟨.inr (j,x),block_not_hub j x⟩
  obtain ⟨u,hu⟩:=((SimpleGraph.connected_iff_exists_forall_reachable _).mp H)
  have he:=tag_preserved_reachable M ((hu v).symm.trans (hu w))
  change some i=some j at he
  have he':i=j:=Option.some.inj he
  have hv:=congrArg Fin.val he'
  simp [i,j] at hv
end
end Graffiti247
