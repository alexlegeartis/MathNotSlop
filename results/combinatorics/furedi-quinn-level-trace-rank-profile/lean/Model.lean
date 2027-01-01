import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Powerset
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]
abbrev Fam (α : Type*) := Finset (Finset α)
def On (X : Finset α) (U : Fam α) : Prop := U ⊆ X.powerset

def Cube (U : Fam α) (a d : Finset α) : Prop :=
  Disjoint a d ∧ ∀ s ⊆ d, a ∪ s ∈ U
def origins (U : Fam α) (d : Finset α) : Fam α :=
  U.filter fun a => Cube U a d
lemma cube_bottom {U : Fam α} {a d : Finset α} (h : Cube U a d) : a∈U := by
  simpa using h.2 ∅ (empty_subset _)
lemma cube_top {U : Fam α} {a d : Finset α} (h : Cube U a d) : a∪d∈U :=
  h.2 d Subset.rfl
@[simp] lemma mem_origins {U : Fam α} {a d : Finset α} : a∈origins U d ↔ Cube U a d := by
  simp [origins, and_iff_right_of_imp cube_bottom]
lemma cube_mono {U V : Fam α} {a d : Finset α} (hU : U⊆V) (h : Cube U a d) : Cube V a d :=
  ⟨h.1,fun s hs=>hU (h.2 s hs)⟩
lemma cube_restrict {U : Fam α} {a d e : Finset α} (h : Cube U a d) (he : e⊆d) : Cube U a e :=
  ⟨Disjoint.mono_right he h.1,fun s hs=>h.2 s (hs.trans he)⟩
lemma cube_shatters {U : Fam α} {a d : Finset α} (h : Cube U a d) : U.Shatters d := by
  intro s hs
  refine ⟨a∪s,h.2 s hs,?_⟩
  rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp h.1.symm, empty_union, inter_eq_right.mpr hs]

def strong (U : Fam α) : Fam α := U.shatterer.filter fun d => (origins U d).Nonempty
@[simp] lemma mem_strong {U : Fam α} {d : Finset α} :
    d∈strong U ↔ ∃ a,Cube U a d := by
  rw [strong,mem_filter,mem_shatterer]
  simp only [Finset.Nonempty,mem_origins]
  exact ⟨fun h=>h.2,fun ⟨a,ha⟩=>⟨cube_shatters ha,a,ha⟩⟩
lemma strong_le_weak (U : Fam α) : strong U⊆U.shatterer := filter_subset _ _
lemma strong_mono {U V : Fam α} (h : U⊆V) : strong U⊆strong V := by
  intro d hd
  obtain ⟨a,ha⟩ := mem_strong.mp hd
  exact mem_strong.mpr ⟨a,cube_mono h ha⟩
lemma strong_down {U : Fam α} {d e : Finset α} (h : d∈strong U) (he : e⊆d) : e∈strong U := by
  obtain ⟨a,ha⟩ := mem_strong.mp h
  exact mem_strong.mpr ⟨a,cube_restrict ha he⟩
lemma weak_on {X : Finset α} {U : Fam α} (h : On X U) : On X U.shatterer := by
  intro d hd
  obtain ⟨a,ha,hda⟩ := (mem_shatterer.mp hd).exists_superset
  exact mem_powerset.mpr (hda.trans (mem_powerset.mp (h ha)))
lemma strong_on {X : Finset α} {U : Fam α} (h : On X U) : On X (strong U) :=
  (strong_le_weak U).trans (weak_on h)
@[simp] lemma empty_mem_strong {U : Fam α} : ∅∈strong U ↔ U.Nonempty := by
  rw [mem_strong]
  exact ⟨fun ⟨a,ha⟩=>⟨a,cube_bottom ha⟩,fun ⟨a,ha⟩=>⟨a,by
    simp [Cube,ha,subset_empty]⟩⟩

abbrev slice0 (U : Fam α) (x : α) := U.nonMemberSubfamily x
abbrev slice1 (U : Fam α) (x : α) := U.memberSubfamily x
@[simp] lemma mem_slice0 {U : Fam α} {x : α} {a : Finset α} :
    a∈slice0 U x ↔ a∈U ∧ x∉a := mem_nonMemberSubfamily
@[simp] lemma mem_slice1 {U : Fam α} {x : α} {a : Finset α} :
    a∈slice1 U x ↔ insert x a∈U ∧ x∉a := mem_memberSubfamily
lemma slice0_on {X : Finset α} {U : Fam α} (h : On X U) (x : α) :
    On (X.erase x) (slice0 U x) := by
  intro a ha
  obtain ⟨ha,hx⟩ := mem_slice0.mp ha
  exact mem_powerset.mpr (subset_erase.mpr ⟨mem_powerset.mp (h ha),hx⟩)
lemma slice1_on {X : Finset α} {U : Fam α} (h : On X U) (x : α) :
    On (X.erase x) (slice1 U x) := by
  intro a ha
  obtain ⟨ha,hx⟩ := mem_slice1.mp ha
  exact mem_powerset.mpr (subset_erase.mpr ⟨(subset_insert _ _).trans (mem_powerset.mp (h ha)),hx⟩)
lemma cube_s0 {U : Fam α} {a d : Finset α} {x : α} :
    Cube (slice0 U x) a d ↔ Cube U a d ∧ x∉a ∧ x∉d := by
  constructor
  · intro h
    obtain ⟨ht,hx⟩ := mem_slice0.mp (cube_top h)
    simp only [mem_union,not_or] at hx
    exact ⟨⟨h.1,fun s hs=>(mem_slice0.mp (h.2 s hs)).1⟩,hx⟩
  · rintro ⟨h,ha,hd⟩
    refine ⟨h.1,fun s hs=>mem_slice0.mpr ⟨h.2 s hs,?_⟩⟩
    simp [ha,notMem_mono hs hd]
lemma cube_s1 {U : Fam α} {a d : Finset α} {x : α} :
    Cube (slice1 U x) a d ↔ Cube U (insert x a) d ∧ x∉a ∧ x∉d := by
  constructor
  · intro h
    obtain ⟨ht,hx⟩ := mem_slice1.mp (cube_top h)
    simp only [mem_union,not_or] at hx
    refine ⟨⟨disjoint_insert_left.mpr ⟨hx.2,h.1⟩,?_⟩,hx⟩
    intro s hs
    simpa [insert_union] using (mem_slice1.mp (h.2 s hs)).1
  · rintro ⟨h,ha,hd⟩
    refine ⟨Disjoint.mono_left (subset_insert _ _) h.1,fun s hs=>mem_slice1.mpr ⟨?_,?_⟩⟩
    · simpa [insert_union] using h.2 s hs
    · simp [ha,notMem_mono hs hd]
lemma cube_inter {U V : Fam α} {a d : Finset α} :
    Cube (U∩V) a d ↔ Cube U a d ∧ Cube V a d := by
  constructor
  · intro h
    exact ⟨cube_mono inter_subset_left h,cube_mono inter_subset_right h⟩
  · rintro ⟨h,g⟩
    exact ⟨h.1,fun s hs=>mem_inter.mpr ⟨h.2 s hs,g.2 s hs⟩⟩
lemma cube_free {U : Fam α} {a d : Finset α} {x : α} (hx : x∉d) :
    Cube (slice0 U x ∩ slice1 U x) a d ↔ Cube U a (insert x d) := by
  rw [cube_inter,cube_s0,cube_s1]
  constructor
  · rintro ⟨⟨h,ha,-⟩,⟨g,-,-⟩⟩
    refine ⟨disjoint_insert_right.mpr ⟨ha,h.1⟩,?_⟩
    intro s hs
    by_cases hxs : x∈s
    · have he : s.erase x⊆d := by
        intro y hy
        have hne := (mem_erase.mp hy).1
        exact (mem_insert.mp (hs (mem_erase.mp hy).2)).resolve_left hne
      have hh := g.2 (s.erase x) he
      have hEq : insert x a ∪ s.erase x = a ∪ s := by
        ext y
        by_cases hy : y=x
        · subst y; simp [hxs]
        · simp [hy]
      rwa [hEq] at hh
    · exact h.2 s (fun y hy=>(mem_insert.mp (hs hy)).resolve_left (fun hyx=>hxs (hyx ▸ hy)))
  · intro h
    have hax : x∉a := (disjoint_insert_right.mp h.1).1
    have hD : Disjoint a d := (disjoint_insert_right.mp h.1).2
    refine ⟨⟨cube_restrict h (subset_insert _ _),hax,hx⟩,⟨⟨disjoint_insert_left.mpr ⟨hx,hD⟩,?_⟩,hax,hx⟩⟩
    intro s hs
    simpa [insert_union] using h.2 (insert x s) (insert_subset_insert _ hs)

end
end FQ
