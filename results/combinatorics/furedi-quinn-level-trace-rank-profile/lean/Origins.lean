import Extremal
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

@[simp] lemma origins_empty (U : Fam α) : origins U ∅=U := by
  ext a
  simp [Cube,subset_empty]
lemma origins_on {X : Finset α} {U : Fam α} (h : On X U) (T : Finset α) :
    On (X\T) (origins U T) := by
  intro a ha
  have H := mem_origins.mp ha
  apply mem_powerset.mpr
  intro x hx
  exact mem_sdiff.mpr ⟨mem_powerset.mp (h (cube_bottom H)) hx,(disjoint_left.mp H.1 hx)⟩

lemma origins_comp (U : Fam α) {T S : Finset α} (hTS : Disjoint T S) :
    origins (origins U T) S=origins U (T∪S) := by
  ext a
  simp only [mem_origins]
  constructor
  · intro H
    have H₀:=mem_origins.mp (cube_bottom H)
    refine ⟨disjoint_union_right.mpr ⟨H₀.1,H.1⟩,?_⟩
    intro v hv
    have hS : v∩S⊆S:=inter_subset_right
    have hT : v∩T⊆T:=inter_subset_right
    have H₁:=mem_origins.mp (H.2 (v∩S) hS)
    have H₂ := H₁.2 (v∩T) hT
    have E : (a∪v∩S)∪v∩T=a∪v := by
      ext x
      simp only [mem_union,mem_inter]
      constructor
      · tauto
      · rintro (ha|hv')
        · exact Or.inl (Or.inl ha)
        · rcases mem_union.mp (hv hv') with ht|hs
          · exact Or.inr ⟨hv',ht⟩
          · exact Or.inl (Or.inr ⟨hv',hs⟩)
    rwa [E] at H₂
  · intro H
    have hd := disjoint_union_right.mp H.1
    refine ⟨hd.2,?_⟩
    intro s hs
    apply mem_origins.mpr
    refine ⟨disjoint_union_left.mpr ⟨hd.1,hTS.symm.mono_left hs⟩,?_⟩
    intro t ht
    rw [union_assoc]
    exact H.2 (s∪t) (union_subset (hs.trans subset_union_right) (ht.trans subset_union_left))

lemma origins_singleton (U : Fam α) (x : α) :
    origins U {x}=slice0 U x∩slice1 U x := by
  ext a
  have H := (cube_free (U:=U) (a:=a) (d:=∅) (x:=x) (notMem_empty x)).symm
  rw [← mem_origins,← mem_origins,origins_empty] at H
  simpa only [insert_empty_eq] using H

lemma origins_ext (U : Fam α) (h : Ext U) (T : Finset α) : Ext (origins U T) := by
  induction T using Finset.induction_on with
  | empty => simpa
  | insert x T hx ih =>
    have hd : Disjoint T {x} := disjoint_singleton_right.mpr hx
    have H := (ext_slices (origins U T) x ih).2.2
    rw [← origins_singleton,origins_comp _ hd,union_singleton] at H
    exact H

lemma strong_origins (U : Fam α) {T S : Finset α} (hTS : Disjoint T S) :
    S∈strong (origins U T) ↔ T∪S∈strong U := by
  simp only [mem_strong,← mem_origins,origins_comp _ hTS]

lemma no_direction_large {X : Finset α} {U : Fam α} {r : ℕ}
    (h : strong U ⊆ X.powerset.filter (fun d=>d.card≤r))
    {d : Finset α} (hd : r<d.card) : origins U d=∅ := by
  by_contra hn
  obtain ⟨a,ha⟩:=nonempty_iff_ne_empty.mpr hn
  have H := h (mem_strong.mpr ⟨a,mem_origins.mp ha⟩)
  exact (not_le_of_gt hd) (mem_filter.mp H).2

#print axioms origins_ext
#print axioms origins_comp
end
end FQ
