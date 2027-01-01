import TwoTrees
open scoped BigOperators
namespace MS
noncomputable section
open Finset

def MultiGraph.cut (G : MultiGraph) (B : Finset ℕ) : Finset ℕ := G.edges.filter fun e =>
  (G.src e∈B ∧ G.dst e∉B) ∨ (G.src e∉B ∧ G.dst e∈B)
def MultiGraph.Connected (G : MultiGraph) : Prop := ∀ B⊆G.vertices, B.Nonempty → B≠G.vertices → (G.cut B).Nonempty
def MultiGraph.EvenCut (G : MultiGraph) : Prop := ∀ B⊆G.vertices, Even (G.cut B).card

lemma MultiGraph.cut_compl (G : MultiGraph) {B : Finset ℕ} (h : B⊆G.vertices) : G.cut (G.vertices\B)=G.cut B := by
  ext e
  simp only [MultiGraph.cut,mem_filter,mem_sdiff]
  constructor <;> intro H <;> refine ⟨H.1,?_⟩
  · have hs := G.mem_src e H.1; have hd := G.mem_dst e H.1
    aesop
  · have hs := G.mem_src e H.1; have hd := G.mem_dst e H.1
    aesop

structure Partition (G : MultiGraph) where
  parts : Finset (Finset ℕ)
  nonempty : ∀ B∈parts,B.Nonempty
  subset : ∀ B∈parts,B⊆G.vertices
  disj : ∀ B∈parts,∀ C∈parts,B≠C → Disjoint B C
  covers : ∀ v∈G.vertices,∃ B∈parts,v∈B

def TreePair (G : MultiGraph) (r : ℕ) : Prop :=
  ∃ (l₁ l₂ : List ℕ) (T U : Finset ℕ), Tree G r l₁ T ∧ Tree G r l₂ U ∧ Disjoint T U ∧
    l₁.Perm (G.vertices.erase r).toList ∧ l₂.Perm (G.vertices.erase r).toList

/-- The classical Nash-Williams--Tutte criterion, in its partition form.
    For a deficient partition the sum of block cut sizes is twice the
    number of cross-block edges, hence at most 4r−6. A rooted tree's
    edges are enumerated in leaf-removal order. -/
def SpanningInput : Prop := ∀ G : MultiGraph, ∀ r∈G.vertices,
  TreePair G r ∨ ∃ P : Partition G, (∑ B∈P.parts,(G.cut B).card)+6≤4*P.parts.card

-- The elementary counting argument adapted from VI-2152 support.
theorem three_small_cuts {ι : Type} (s : Finset ι) (d : ι→ℕ)
    (he : ∀ i∈s,Even (d i)) (hp : ∀ i∈s,0<d i)
    (hb : (∑ i∈s,d i)+6≤4*s.card) : 3≤(s.filter fun i=>d i=2).card := by
  classical
  have h : (∑ _i∈s,(4:ℕ)) ≤ ∑ i∈s,(d i+(if d i=2 then 2 else 0)) := by
    apply sum_le_sum; intro i hi
    obtain ⟨k,hk⟩ := he i hi
    have hh := hp i hi
    split <;> omega
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  omega

theorem small_cut_away {ι : Type} [DecidableEq ι] (s : Finset ι) (d : ι→ℕ)
    (a b : ι) (h : 3≤(s.filter fun i=>d i=2).card) : ∃ i∈s,d i=2 ∧ i≠a ∧ i≠b := by
  by_contra! hn
  have sub : (s.filter fun i=>d i=2)⊆({a,b}:Finset ι) := by
    intro i hi
    obtain ⟨hs,hd⟩ := mem_filter.mp hi
    by_cases ha : i=a
    · simp [ha]
    · simp [hn i hs hd ha]
  have hc := card_le_card sub
  have hu := card_insert_le a ({b}:Finset ι)
  rw [card_singleton] at hu
  omega

def GoodCut (G : MultiGraph) (r : ℕ) (B : Finset ℕ) : Prop :=
    B⊆G.vertices.erase r ∧ B.Nonempty ∧ B≠G.vertices.erase r ∧ (G.cut B).card=2

theorem tree_or_cut (prior : SpanningInput) (G : MultiGraph) (r : ℕ) (hr : r∈G.vertices)
    (hc : G.Connected) (he : G.EvenCut) : TreePair G r ∨ ∃ B, GoodCut G r B := by
  rcases prior G r hr with h|⟨P,hP⟩
  · exact Or.inl h
  have hcard : 2≤P.parts.card := by omega
  have hproper (B : Finset ℕ) (hB : B∈P.parts) : B≠G.vertices := by
    intro hEq
    have hne : (P.parts.erase B).Nonempty := by
      apply card_pos.mp; rw [card_erase_of_mem hB]; omega
    obtain ⟨D,hD⟩ := hne
    obtain ⟨hne,hD'⟩ := mem_erase.mp hD
    obtain ⟨x,hx⟩ := P.nonempty D hD'
    exact (disjoint_left.mp (P.disj D hD' B hB hne)) hx (hEq ▸ P.subset D hD' hx)
  have hsmall := three_small_cuts P.parts (fun B=>(G.cut B).card)
    (fun B hB=>he B (P.subset B hB)) (fun B hB=>card_pos.mpr (hc B (P.subset B hB) (P.nonempty B hB) (hproper B hB))) hP
  obtain ⟨A,hA,hrA⟩ := P.covers r hr
  have hne : (P.parts.erase A).Nonempty := by
    apply card_pos.mp; rw [card_erase_of_mem hA]; omega
  obtain ⟨D,hD⟩ := hne
  obtain ⟨hDA,hD'⟩ := mem_erase.mp hD
  obtain ⟨B,hB,hcut,hBA,hBD⟩ := small_cut_away P.parts (fun B=>(G.cut B).card) A D hsmall
  have hrB : r∉B := fun h=>disjoint_left.mp (P.disj A hA B hB hBA.symm) hrA h
  have hrD : r∉D := fun h=>disjoint_left.mp (P.disj A hA D hD' hDA.symm) hrA h
  have hsub : B⊆G.vertices.erase r := fun x hx=>mem_erase.mpr ⟨fun h=>hrB (h ▸ hx),P.subset B hB hx⟩
  have hneq : B≠G.vertices.erase r := by
    intro hEq
    obtain ⟨x,hx⟩ := P.nonempty D hD'
    have hxE : x∈G.vertices.erase r := mem_erase.mpr ⟨fun h=>hrD (h ▸ hx),P.subset D hD' hx⟩
    exact disjoint_left.mp (P.disj B hB D hD' hBD) (hEq ▸ hxE) hx
  exact Or.inr ⟨B,hsub,P.nonempty B hB,hneq,hcut⟩

end
end MS
