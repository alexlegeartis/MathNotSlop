import Model
import Cut
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.Nodup
open Finset
namespace Graffiti247
noncomputable section

variable {A:Type*}

/-- Every vertex, including vertices in the set itself, has a neighbor in it. -/
def TotDom (G:SimpleGraph A) (D:Finset A) : Prop := ∀ v, ∃ w∈D,G.Adj v w

/-- The minimum cardinality of a total dominating set. We use this only for
nonempty witness sets (graphs with positive degree). -/
def gamma (G:SimpleGraph A) : ℕ := sInf {m:ℕ | ∃ D:Finset A, D.card=m ∧ TotDom G D}
lemma gamma_le {G:SimpleGraph A} {D:Finset A} (h:TotDom G D) : gamma G≤D.card :=
  Nat.sInf_le (show D.card∈{m:ℕ | ∃ D:Finset A,D.card=m ∧ TotDom G D} from ⟨D,rfl,h⟩)
lemma gamma_spec {G:SimpleGraph A} (h:∃ D:Finset A,TotDom G D) : ∃ D:Finset A,D.card=gamma G ∧ TotDom G D := by
  obtain ⟨D,hD⟩:=h
  exact Nat.sInf_mem (s:={m:ℕ | ∃ D:Finset A,D.card=m ∧ TotDom G D}) ⟨D.card,D,rfl,hD⟩
lemma gamma_ge {G:SimpleGraph A} {m:ℕ} (h:∃ D:Finset A,TotDom G D)
    (hl:∀ D:Finset A,TotDom G D→m≤D.card) : m≤gamma G := by
  obtain ⟨D,hE,hD⟩:=gamma_spec h
  rw [←hE]; exact hl D hD

/-- Nonempty simple paths, with singleton paths allowed, partitioning the graph.
Nodup of the flattened list says that paths are individually simple and
pairwise vertex-disjoint. The last condition covers every vertex. -/
def PathCover (G:SimpleGraph A) (ps:List (List A)) : Prop :=
  (∀ p∈ps,p≠[] ∧ p.IsChain G.Adj) ∧ ps.flatten.Nodup ∧ ∀ v,v∈ps.flatten

def pnum (G:SimpleGraph A) : ℕ := sInf {m:ℕ | ∃ ps:List (List A),ps.length=m ∧ PathCover G ps}
lemma pnum_le {G:SimpleGraph A} {ps:List (List A)} (h:PathCover G ps) : pnum G≤ps.length :=
  Nat.sInf_le (show ps.length∈{m:ℕ | ∃ ps:List (List A),ps.length=m ∧ PathCover G ps} from ⟨ps,rfl,h⟩)
lemma path_exists [Fintype A] (G:SimpleGraph A) : ∃ ps:List (List A),PathCover G ps := by
  classical
  let l:List A:=Finset.univ.toList
  let ps:=l.map (fun v=>[v])
  have H (l:List A):(l.map (fun v=>[v])).flatten=l:=by induction l <;> simp_all
  have he:ps.flatten=l:=H l
  refine ⟨ps,?_,?_,?_⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hp
    simp
  · rw [he]; exact Finset.nodup_toList _
  · intro v; rw [he]; simp [l]
lemma pnum_spec [Fintype A] (G:SimpleGraph A) : ∃ ps:List (List A),ps.length=pnum G ∧ PathCover G ps := by
  obtain ⟨ps,hps⟩:=path_exists G
  exact Nat.sInf_mem (s:={m:ℕ | ∃ ps:List (List A),ps.length=m ∧ PathCover G ps}) ⟨ps.length,ps,rfl,hps⟩
lemma pnum_ge [Fintype A] {G:SimpleGraph A} {m:ℕ} (hl:∀ ps:List (List A),PathCover G ps→m≤ps.length) : m≤pnum G := by
  obtain ⟨ps,he,hps⟩:=pnum_spec G
  rw [←he]; exact hl ps hps

variable {b n s:ℕ} (M:Model n s)
lemma cut_card : (Finset.univ.filter (fun v:V b n s=>tag v=none)).card=s := by
  classical
  have he:Finset.univ.filter (fun v:V b n s=>tag v=none)=Finset.univ.map hubEmb:=by
    apply Finset.ext
    intro v
    constructor
    · intro hv
      have H:tag v=none:=(Finset.mem_filter.mp hv).2
      cases v with
      | inl j => exact Finset.mem_map.mpr ⟨j,mem_univ _,rfl⟩
      | inr v => rcases v with ⟨i,x⟩; contradiction
    · intro hv
      obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hv
      exact Finset.mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- A path cover crosses the cut only through its `s` cut vertices.
Every block is hit, so at most one new block run can be charged to each
path start or cut-vertex occurrence. -/
theorem cut_pnum_lower (hn:0<n) : b-s≤pnum (M.graph b) := by
  apply pnum_ge
  intro ps hps
  have H:=PathCut.cover (tag:=tag (b:=b) (n:=n) (s:=s))
    (R:=(M.graph b).Adj)
    (fun x y i j he hi hj=>M.tag_edge he hi hj)
    (fun i=>⟨Sum.inr (i,⟨0,hn⟩),rfl⟩) ps (fun p hp=>(hps.1 p hp).2) hps.2.1 hps.2.2
  rw [cut_card] at H
  omega
end
end Graffiti247
