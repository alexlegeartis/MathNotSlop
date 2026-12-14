import Energy
import NoShort
import OverlapTuples

namespace OSP.Erdos827
noncomputable section
variable {V : Type*} [DecidableEq V]

def intersectStock (E : Edges V) (i : ℕ) : Edges V :=
  (((E ×ˢ E).filter (fun P => P.1≠P.2 ∧ (P.1∩P.2).card=i)).image
    (fun P => P.1∪P.2)).filter (fun S => S.card=12-i)

theorem intersectStock_bound (E : Edges V) (i M : ℕ)
    (sz : ∀ A ∈ E, (A : Finset V).card=6)
    (codeg : ∀ S : Finset V, S.card=i → (edgesThrough E S).card≤M) :
    (intersectStock E i).card≤E.card*((6:ℕ).choose i*M) := by
  apply (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans _)
  apply (Finset.card_le_card (t := (E ×ˢ E).filter fun P => i≤(P.1∩P.2).card) _).trans
    (overlapping_pairs_bound E i M sz codeg)
  intro P hP
  obtain ⟨hE,_,h⟩ := Finset.mem_filter.mp hP
  exact Finset.mem_filter.mpr ⟨hE,h.ge⟩

theorem pair_registered {E : Edges V} {A B : Finset V} (hA : A∈E) (hB : B∈E)
    (hne : A≠B) (sz : ∀ A ∈ E, (A : Finset V).card=6) :
    A∪B∈intersectStock E (A∩B).card := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(A,B),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hA,hB⟩,hne,rfl⟩,rfl⟩,?_⟩
  have h := Finset.card_union_add_card_inter A B
  rw [sz A hA,sz B hB] at h
  omega

def pairSupports (E : Edges V) : Edges V :=
  intersectStock E 2 ∪ intersectStock E 3 ∪ intersectStock E 4 ∪ intersectStock E 5

def combined {n : ℕ} (p : Fin n → Point) : Edges (Fin n) :=
  smallEdges p 4 ∪ smallEdges p 5 ∪ pairSupports (sixEdges p) ∪
    triSupports (sixEdges p) ∪ quadSupports (sixEdges p)

def restrict (E : Edges V) (U : Finset V) : Edges V := E.filter fun S => S ⊆ U

theorem avoid_pairs {E : Edges V} {U : Finset V}
    (sz : ∀ A ∈ E, (A : Finset V).card=6)
    (h : ∀ S ∈ pairSupports E, ¬S ⊆ U) : Linear (restrict E U) := by
  intro A B hA hB hne
  obtain ⟨hAe,hAu⟩ := Finset.mem_filter.mp hA
  obtain ⟨hBe,hBu⟩ := Finset.mem_filter.mp hB
  by_contra! hh
  have hlt : (A∩B).card < 6 := by
    rw [← sz A hAe]
    apply Finset.card_lt_card
    refine lt_of_le_of_ne Finset.inter_subset_left ?_
    intro he
    have hab : A ⊆ B := he ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hab (by rw [sz A hAe,sz B hBe]))
  have hm := pair_registered hAe hBe hne sz
  have hs : A∪B∈pairSupports E := by
    unfold pairSupports
    simp only [Finset.mem_union]
    obtain hi|hi|hi|hi : (A∩B).card=2 ∨ (A∩B).card=3 ∨ (A∩B).card=4 ∨ (A∩B).card=5 := by omega
    all_goals rw [hi] at hm; tauto
  exact h _ hs (Finset.union_subset hAu hBu)

theorem avoided_cycles {n : ℕ} (p : Fin n → Point) (U : Finset (Fin n))
    (noBad : ∀ S∈combined p, ¬S ⊆ U) :
    Linear (restrict (sixEdges p) U) ∧ ¬HasTri (restrict (sixEdges p) U) ∧
      ¬HasQuad (restrict (sixEdges p) U) := by
  have hf : restrict (sixEdges p) U ⊆ sixEdges p := Finset.filter_subset _ _
  have hu : ∀ A∈restrict (sixEdges p) U, A ⊆ U := fun _ h => (Finset.mem_filter.mp h).2
  have hl := avoid_pairs (U := U) (sixEdges_card p) (fun S h => noBad S (by
    simp only [combined,Finset.mem_union]; tauto))
  have htri : ¬HasTri (restrict (sixEdges p) U) := by
    intro h
    obtain ⟨S,hs,hsu⟩ := tri_registered hf hu hl (sixEdges_card p) h
    exact noBad S (by simp only [combined,Finset.mem_union]; tauto) hsu
  refine ⟨hl,htri,fun h => ?_⟩
  obtain ⟨S,hs,hsu⟩ := quad_registered hf hu hl htri (sixEdges_card p) h
  exact noBad S (by simp only [combined,Finset.mem_union]; tauto) hsu

theorem avoided_collisions {n : ℕ} (p : Fin n → Point) (U : Finset (Fin n))
    (noBad : ∀ S∈combined p, ¬S ⊆ U)
    (indep : ∀ S ∈ sixEdges p, ¬S ⊆ U) :
    ∀ A B : Finset (Fin n), A.card=3 → B.card=3 → A≠B →
      A ⊆ U → B ⊆ U → actualRadiusSq p A≠actualRadiusSq p B := by
  intro A B hA hB hne hAu hBu heq
  have hb : (A∪B).card≤6 := by
    have h := Finset.card_union_add_card_inter A B
    omega
  have ha : 3<(A∪B).card := by
    by_contra! hle
    have eq := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := A) (s₂ := B))
      (show (A∪B).card≤A.card by omega)
    have eq' := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := A) (s₂ := B))
      (show (A∪B).card≤B.card by omega)
    exact hne (eq.trans eq'.symm)
  have hU := Finset.union_subset hAu hBu
  obtain h|h|h : (A∪B).card=4 ∨ (A∪B).card=5 ∨ (A∪B).card=6 := by omega
  · have hm := mem_smallEdges_of_pair p A B hA hB hne h heq
    exact noBad _ (by simp only [combined,Finset.mem_union]; tauto) hU
  · have hm := mem_smallEdges_of_pair p A B hA hB hne h heq
    exact noBad _ (by simp only [combined,Finset.mem_union]; tauto) hU
  · have hd : A∩B=∅ := by
      apply Finset.card_eq_zero.mp
      have hc := Finset.card_union_add_card_inter A B
      omega
    exact indep _ (mem_sixEdges_of_disjoint_pair p A B hA hB (Finset.disjoint_iff_inter_eq_empty.mpr hd) heq) hU

#print axioms avoided_cycles
#print axioms avoided_collisions
end
end OSP.Erdos827
