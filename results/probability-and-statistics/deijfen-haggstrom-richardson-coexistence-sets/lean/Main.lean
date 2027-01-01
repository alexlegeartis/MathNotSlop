module
public import ModelAudit
@[expose] public section
open Set
namespace DH

/-- The question in Deijfen–Häggström 2006 §4, p.342, without
the restriction excluding finite accumulation points.
The only external input is the explicitly typed generic standard
Richardson-process construction with independent exponential clocks. -/
theorem original_question (M : RichardsonConstruction) (S : Set ℝ)
    (hS : S ⊆ Ici 1) (hc : S.Countable) :
    ∃ G : GraphData, G.degree≤3 ∧ Coex M G=S :=
  realize_countable M S hS hc

/-- Every relatively open set of allowed rates together with an
arbitrary countable set is realized on a graph of degree at most 3. -/
theorem realization (M : RichardsonConstruction) (O C : Set ℝ)
    (hO : RelOpen O) (hC : C⊆Ici 1) (hc : C.Countable) :
    ∃ G : GraphData,G.degree≤3 ∧ Coex M G=O∪C :=
  realize_open_countable M O C hO hC hc

/-- The entire pinned SLOP classification. The converse uses the
earlier boundary theorem (Deijfen–Häggström, Theorem 4.1).
No assumption on the new graph's rate set, layer behavior, or
exponential-tail geometry is hidden in the generic construction. -/
theorem classification (M : RichardsonConstruction) (prior : PriorBoundary M)
    (S : Set ℝ) :
    (∃ G : GraphData,Coex M G=S) ↔
      ∃ (O C : Set ℝ),RelOpen O ∧ C⊆Ici 1 ∧ C.Countable ∧ S=O∪C := by
  constructor
  · rintro ⟨G,rfl⟩
    exact coex_form M prior G
  · rintro ⟨O,C,hO,hC,hc,rfl⟩
    obtain ⟨G,_,hG⟩ := realization M O C hO hC hc
    exact ⟨G,hG⟩

theorem classification_degree_three (M : RichardsonConstruction) (prior : PriorBoundary M)
    (S : Set ℝ) :
    (∃ G : GraphData,Coex M G=S) ↔
      ∃ G : GraphData,G.degree≤3 ∧ Coex M G=S := by
  constructor
  · intro h
    obtain ⟨O,C,hO,hC,hc,rfl⟩ := (classification M prior S).mp h
    exact realization M O C hO hC hc
  · rintro ⟨G,_,h⟩
    exact ⟨G,h⟩

#print axioms DH.original_question
#print axioms DH.realization
#print axioms DH.classification
#print axioms DH.classification_degree_three
#print axioms DH.coex_bands
#print axioms DH.coex_two_seeds
#print axioms DH.ClockLaw.coex_measurable
#print axioms DH.ray_empty
end DH
