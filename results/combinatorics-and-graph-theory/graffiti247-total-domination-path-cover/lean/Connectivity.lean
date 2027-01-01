import Models
import Spare
import Hub
open Finset
namespace Graffiti247
noncomputable section

variable {A:Type*}
/-- Delete precisely the indicated vertices (the ordinary induced graph). -/
def remaining (G:SimpleGraph A) (D:Finset A) := G.induce {v:A | v∉D}

/-- The usual vertex connectivity condition: the graph has more than `s`
vertices and no removal of fewer than s vertices disconnects it. -/
def VertexConnected [Fintype A] (G:SimpleGraph A) (s:ℕ) : Prop :=
  s<Fintype.card A ∧ ∀ D:Finset A,D.card<s→(remaining G D).Connected

lemma edge_remain {G:SimpleGraph A} {D:Finset A} {x y:A} (hx:x∉D) (hy:y∉D) (h:G.Adj x y) :
  (remaining G D).Adj ⟨x,hx⟩ ⟨y,hy⟩ := h

variable {b n s:ℕ} (M:Model n s)

def blockVertex (i:Fin b) (x:Fin n) : V b n s := .inr (i,x)
def hubVertex (j:Fin s) : V b n s := .inl j
lemma blockVertex_inj (i:Fin b) : Function.Injective (blockVertex (s:=s) (n:=n) i) := by
  intro x y h
  exact congrArg Prod.snd (Sum.inr.inj h)
lemma hubVertex_inj : Function.Injective (hubVertex (b:=b) (n:=n) (s:=s)):=Sum.inl_injective

/-- Surviving vertices of a single block have a common surviving neighbor:
exclude the two vertices and their mates from any deleted set. -/
lemma block_reachable (D:Finset (V b n s)) (hd:D.card+4<n) (i:Fin b) (x y:Fin n)
    (hx:blockVertex (s:=s) i x∉D) (hy:blockVertex (s:=s) i y∉D) :
    (remaining (M.graph b) D).Reachable ⟨blockVertex i x,hx⟩ ⟨blockVertex i y,hy⟩ := by
  obtain ⟨z,hz,hzx,hzmx,hzy,hzmy⟩:=Spare.hub D (blockVertex (s:=s) i) (blockVertex_inj i) M.mate x y hd
  have h1:(M.graph b).Adj (blockVertex i x) (blockVertex i z) := ⟨rfl,hzx.symm,hzmx.symm⟩
  have h2:(M.graph b).Adj (blockVertex i y) (blockVertex i z) := ⟨rfl,hzy.symm,hzmy.symm⟩
  exact (edge_remain hx hz h1).reachable.trans ((edge_remain hy hz h2).reachable.symm)

/-- In a block with distinct port labels, fewer than s deletions cannot
hit all s pairwise vertex-disjoint attachment edges. -/
lemma intact_port (D:Finset (V b n s)) (hd:D.card<s) (i:Fin b) (a:Fin s↪Fin n) :
    ∃ j:Fin s,hubVertex (b:=b) (n:=n) j∉D ∧ blockVertex (s:=s) i (a j)∉D := by
  classical
  let f:Fin s→V b n s:=fun j=>if hubVertex j∈D then hubVertex j else blockVertex i (a j)
  have hf:Function.Injective f:=by
    intro j k H
    by_cases hj:hubVertex (b:=b) (n:=n) j∈D <;> by_cases hk:hubVertex (b:=b) (n:=n) k∈D
    · exact hubVertex_inj (by simpa [f,hj,hk] using H)
    · have h:hubVertex (b:=b) (n:=n) j=blockVertex i (a k):=by simpa [f,hj,hk] using H
      exact (Sum.inl_ne_inr h).elim
    · have h:blockVertex (s:=s) i (a j)=hubVertex k:=by simpa [f,hj,hk] using H
      exact (Sum.inr_ne_inl h).elim
    · exact a.injective (blockVertex_inj i (by simpa [f,hj,hk] using H))
  obtain ⟨j,hj⟩:=Spare.survives D f hf hd
  have h0:hubVertex (b:=b) (n:=n) j∉D:=by intro H; exact hj (by simp [f,H])
  exact ⟨j,h0,by simpa [f,h0] using hj⟩

/-- An untouched block connects all surviving hubs, and every surviving
block connects to one such hub. This proves actual induced-graph connectivity. -/
theorem connect_after (hb:0<b) (hsb:s≤b) (D:Finset (V b n s)) (hd:D.card<s) (hsmall:D.card+4<n)
    (a:Fin s↪Fin n) (ha:∀ j,M.port (a j)=some j) : (remaining (M.graph b) D).Connected := by
  classical
  let f:V b n s→Fin b:=fun v=>match v with | .inl _=>⟨0,hb⟩ | .inr p=>p.1
  obtain ⟨i0,hi0⟩:=Spare.untouched D f (hd.trans_le hsb)
  have allBlock:∀ x:Fin n,blockVertex (s:=s) i0 x∉D:=fun x=>hi0 _ rfl
  obtain ⟨j0,hj0⟩:=Spare.survives D (hubVertex (b:=b) (n:=n)) hubVertex_inj hd
  let start : {v:V b n s // v∉D}:=⟨hubVertex j0,hj0⟩
  have reachHub (j:Fin s) (hj:hubVertex (b:=b) (n:=n) j∉D) :
      (remaining (M.graph b) D).Reachable start ⟨hubVertex j,hj⟩ := by
    have H1:(M.graph b).Adj (hubVertex j0) (blockVertex i0 (a j0)):=ha j0
    have H2:(M.graph b).Adj (blockVertex i0 (a j)) (hubVertex j):=ha j
    exact ((edge_remain hj0 (allBlock _) H1).reachable.trans (block_reachable M D hsmall i0 (a j0) (a j) (allBlock _) (allBlock _))).trans (edge_remain (allBlock _) hj H2).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨start,?_⟩
  rintro ⟨v,hv⟩
  cases v with
  | inl j => exact reachHub j hv
  | inr v =>
    rcases v with ⟨i,x⟩
    obtain ⟨j,hj,ha'⟩:=intact_port D hd i a
    have H:(M.graph b).Adj (hubVertex j) (blockVertex i (a j)):=ha j
    exact ((reachHub j hj).trans (edge_remain hj ha' H).reachable).trans (block_reachable M D hsmall i (a j) x ha' hv)

lemma first_connected {n b:ℕ} (hn:5≤n) (hb:0<b) : ((firstModel (by omega:2≤n)).graph b).Connected := by
  let hn2:2≤n:=by omega
  let M:=firstModel hn2
  let a:Fin 1↪Fin n:=⟨fun _=>zeroV hn2,fun _ _ _=>Subsingleton.elim _ _⟩
  have H:=connect_after M (b:=b) hb (by omega:1≤b) ∅ (by simp) (by simp; omega) a (by intro j; have hj:j=0:=Subsingleton.elim _ _; subst j; exact first_port_zero hn2)
  -- Transport reachability from the induced graph on the full vertex set.
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  obtain ⟨v,hv⟩:=((SimpleGraph.connected_iff_exists_forall_reachable _).mp H)
  refine ⟨v.val,fun w=>?_⟩
  let w' : {v:V b n 1 // v∉(∅:Finset (V b n 1))}:=⟨w,by simp⟩
  have Hw:=hv w'
  let f : remaining (M.graph b) ∅ →g M.graph b := { toFun := Subtype.val, map_rel' := fun h=>h }
  exact Hw.map f

/-- The second construction is s-vertex-connected. -/
theorem high_vertex_connected {r s:ℕ} (hs:2≤s) (hr:3*s<r) (he:Even s) :
    VertexConnected ((highModel (by omega:s≤r+1) he).graph r) s := by
  let hsn:s≤r+1:=by omega
  let M:=highModel hsn he
  have hp:0<r*(r+1):=Nat.mul_pos (by omega) (by omega)
  refine ⟨by rw [card_vertices]; omega,?_⟩
  intro D hd
  let a:Fin s↪Fin (r+1):=⟨portLabel hsn,portLabel_inj hsn⟩
  exact connect_after M (by omega) (by omega) D hd (by omega) a (high_portLabel hsn he)
end
end Graffiti247
