module
public import Ray
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set Finset Filter
namespace DH

/-- Relative openness is explicitly expressed in the ambient real line. -/
def RelOpen (O : Set ℝ) : Prop := ∃ U : Set ℝ, IsOpen U ∧ O=U∩Ici 1

abbrev Singles (U C : Set ℝ) := {x : ℝ // x∈C ∪ ({1}∩U)}
abbrev Intervals (U : Set ℝ) :=
  {p : ℚ×ℚ // (1:ℝ)≤(p.1:ℝ) ∧ (p.1:ℝ)<(p.2:ℝ) ∧ Ioo (p.1:ℝ) (p.2:ℝ)⊆U}
abbrev Code (U C : Set ℝ) := Singles U C ⊕ Intervals U

theorem single_bound {U C : Set ℝ} (hC : C⊆Ici 1) (s : Singles U C) : 1≤s.val := by
  rcases s.property with h|h
  · exact hC h
  · have hh : s.val=1 := h.1
    rw [hh]

noncomputable def bandOf {U C : Set ℝ} (hC : C⊆Ici 1) : Code U C→Band
  | .inl s => singletonBand s.val (single_bound hC s)
  | .inr p => intervalBand (p.val.1:ℝ) (p.val.2:ℝ) p.property.1 p.property.2.1

theorem bandOf_sound {U C : Set ℝ} (hC : C⊆Ici 1) (s : Code U C) {x : ℝ}
    (h : (bandOf hC s).mem x) : x∈(U∩Ici 1)∪C := by
  rcases s with s|p
  · have hh : x=s.val := (singleton_mem s.val (single_bound hC s) x).mp h
    rw [hh]
    rcases s.property with h|h
    · exact Or.inr h
    · exact Or.inl ⟨h.2,by have he : s.val=1 := h.1; simp [he]⟩
  · have hh := (interval_mem (p.val.1:ℝ) (p.val.2:ℝ) p.property.1 p.property.2.1 x).mp h
    exact Or.inl ⟨p.property.2.2 hh,p.property.1.trans hh.1.le⟩

theorem bandOf_complete {U C : Set ℝ} (hU : IsOpen U) (hC : C⊆Ici 1) {x : ℝ}
    (h : x∈(U∩Ici 1)∪C) : ∃ s : Code U C,(bandOf hC s).mem x := by
  rcases h with ⟨hx,h1⟩|hx
  · rcases lt_or_eq_of_le (show (1:ℝ)≤x from h1) with hlt|he
    · obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
      have hh : max 1 a<x := max_lt hlt ha
      obtain ⟨p,hp,hpx⟩ := exists_rat_btwn hh
      obtain ⟨q,hxq,hq⟩ := exists_rat_btwn hb
      have hp1 : (1:ℝ)≤p := (le_max_left _ _).trans hp.le
      have hpq : (p:ℝ)<q := hpx.trans hxq
      have hsub : Ioo (p:ℝ) (q:ℝ)⊆U := by
        intro y hy
        exact hab ⟨((le_max_right _ _).trans_lt hp).trans hy.1,hy.2.trans hq⟩
      exact ⟨Sum.inr ⟨(p,q),hp1,hpq,hsub⟩,(interval_mem (p:ℝ) (q:ℝ) hp1 hpq x).mpr ⟨hpx,hxq⟩⟩
    · have hsingle : x∈C∪({1}∩U) := Or.inr ⟨he.symm,hx⟩
      exact ⟨Sum.inl ⟨x,hsingle⟩,(singleton_mem x (show (1:ℝ)≤x from h1) x).mpr rfl⟩
  · exact ⟨Sum.inl ⟨x,Or.inl hx⟩,(singleton_mem x (hC hx) x).mpr rfl⟩

theorem represent {U C : Set ℝ} (hU : IsOpen U) (hC : C⊆Ici 1) (hc : C.Countable)
    (hne : ((U∩Ici 1)∪C).Nonempty) :
    ∃ B : ℕ→Band,∀ x : ℝ,x∈(U∩Ici 1)∪C ↔ ∃ i>0,(B i).mem x := by
  classical
  have hh : (C∪({1}∩U)).Countable := hc.union ((Set.countable_singleton 1).mono inter_subset_left)
  haveI : Countable (Singles U C) := hh.to_subtype
  haveI : Countable (Code U C) := inferInstance
  obtain ⟨x,hx⟩ := hne
  obtain ⟨s,hs⟩ := bandOf_complete hU hC hx
  haveI : Nonempty (Code U C) := ⟨s⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Code U C)
  let B : ℕ→Band := fun i=>bandOf hC (f (i-1))
  refine ⟨B,fun x=>?_⟩
  constructor
  · intro hx
    obtain ⟨s,hs⟩ := bandOf_complete hU hC hx
    obtain ⟨j,hj⟩ := hf s
    exact ⟨j+1,by omega,by simpa [B,hj] using hs⟩
  · rintro ⟨i,hi,hm⟩
    exact bandOf_sound hC _ hm

theorem realize_open_countable (M : RichardsonConstruction) (O C : Set ℝ)
    (hO : RelOpen O) (hC : C⊆Ici 1) (hc : C.Countable) :
    ∃ G : GraphData,G.degree≤3 ∧ Coex M G=O∪C := by
  obtain ⟨U,hU,rfl⟩ := hO
  by_cases h : ((U∩Ici 1)∪C).Nonempty
  · obtain ⟨B,hB⟩ := represent hU hC hc h
    refine ⟨ClockLaw.graphB B,le_rfl,?_⟩
    ext x
    exact (coex_bands M B x).trans (hB x).symm
  · refine ⟨ray,by decide,?_⟩
    rw [ray_empty]
    exact (Set.not_nonempty_iff_eq_empty.mp h).symm

/-- The prior Deijfen–Häggström 2006 Theorem 4.1: the part of
the coexistence set on its boundary is countable. The ambient real
boundary is equivalent to the relative version up to {1}. -/
abbrev PriorBoundary (M : RichardsonConstruction) :=
  ∀ G : GraphData,((Coex M G)∩frontier (Coex M G)).Countable

theorem coex_form (M : RichardsonConstruction) (prior : PriorBoundary M) (G : GraphData) :
    ∃ O C : Set ℝ, RelOpen O ∧ C⊆Ici 1 ∧ C.Countable ∧ Coex M G=O∪C := by
  
  classical
  let S:=Coex M G
  have hS : S⊆Ici 1 := by
    intro x hx
    obtain ⟨h,_,_,_,_⟩ := hx
    exact h
  let O:=interior S
  let C:=S\O
  have hOS : O⊆S := interior_subset
  have hCS : C⊆S := diff_subset
  have hOC : RelOpen O := ⟨O,isOpen_interior,(inter_eq_left.mpr (hOS.trans hS)).symm⟩
  have hcount : C.Countable := (prior G).mono (by
    intro x hx
    change x∈S ∧ x∉interior S at hx
    exact ⟨hx.1,show x∈frontier S from ⟨subset_closure hx.1,hx.2⟩⟩)
  refine ⟨O,C,hOC,hCS.trans hS,hcount,?_⟩
  ext x
  exact ⟨fun hx=>if h:x∈O then Or.inl h else Or.inr ⟨hx,h⟩,
    fun h=>h.elim (fun hx=>hOS hx) (fun hh=>hh.1)⟩

theorem realize_countable (M : RichardsonConstruction) (C : Set ℝ) (hC : C⊆Ici 1)
    (hc : C.Countable) : ∃ G : GraphData,G.degree≤3 ∧ Coex M G=C := by
  have ho : RelOpen (∅ : Set ℝ) := ⟨∅,isOpen_empty,by simp⟩
  simpa using realize_open_countable M ∅ C ho hC hc

#print axioms DH.realize_open_countable
#print axioms DH.realize_countable
#print axioms DH.coex_form
end DH
