import Mathlib.Topology.Clopen
import Mathlib.Topology.Bases
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable

open Set Filter TopologicalSpace
open scoped Topology
namespace ADM
universe u
variable {X : Type u} [TopologicalSpace X]

/-- The clopen separation formulation of C-sets. The equivalence with the
source's arbitrary intersection definition is proved below. -/
def IsCSet (A : Set X) : Prop :=
  ∀ y : X, y ∉ A → ∃ D : Set X, IsClopen D ∧ A ⊆ D ∧ y ∉ D

/-- Intersection of all clopen supersets, without an additional topology. -/
def cHull (A : Set X) : Set X := {y | ∀ D : Set X, IsClopen D → A ⊆ D → y ∈ D}

lemma subset_cHull (A : Set X) : A ⊆ cHull A := by
  intro x hx D hD hAD
  exact hAD hx

lemma cHull_isCSet (A : Set X) : IsCSet (cHull A) := by
  classical
  intro y hy
  change ¬ (∀ D : Set X, IsClopen D → A ⊆ D → y ∈ D) at hy
  push Not at hy
  obtain ⟨D, hD, hAD, hyD⟩ := hy
  exact ⟨D,hD,fun z hz => hz D hD hAD,hyD⟩

lemma cset_eq_hull {A : Set X} (h : IsCSet A) : cHull A = A := by
  apply Subset.antisymm ?_ (subset_cHull A)
  intro x hx
  by_contra hxA
  obtain ⟨D,hD,hAD,hxD⟩ := h x hxA
  exact hxD (hx D hD hAD)

/-- Exact source definition: a C-set is an intersection of clopen sets.
The indexing family may be empty (the intersection is then the whole space). -/
theorem cset_iff_intersection (A : Set X) : IsCSet A ↔
    ∃ ℱ : Set (Set X), (∀ D ∈ ℱ, IsClopen D) ∧ A = ⋂₀ ℱ := by
  constructor
  · intro h
    refine ⟨{D | IsClopen D ∧ A ⊆ D},fun D hD => hD.1,?_⟩
    calc
      A = cHull A := (cset_eq_hull h).symm
      _ = ⋂₀ {D : Set X | IsClopen D ∧ A ⊆ D} := by
        ext x
        change (∀ D : Set X, IsClopen D → A ⊆ D → x ∈ D) ↔ _
        exact ⟨fun hx => mem_sInter.mpr fun D hD => hx D hD.1 hD.2,
          fun hx D hD hAD => mem_sInter.mp hx D ⟨hD,hAD⟩⟩
  · rintro ⟨ℱ,hℱ,hA⟩ y hy
    have he : ∃ D ∈ ℱ, y ∉ D := by
      classical
      by_contra! hh
      apply hy
      rw [hA]
      exact mem_sInter.mpr hh
    obtain ⟨D,hD,hyD⟩ := he
    refine ⟨D,hℱ D hD,?_,hyD⟩
    rw [hA]
    exact sInter_subset_of_mem hD

/-- The source neighborhood basis formulation of almost zero-dimensionality. -/
def IsAZD (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ p : X, ∀ U ∈ 𝓝 p, ∃ A : Set X, IsCSet A ∧ A ∈ 𝓝 p ∧ A ⊆ U

/-- The paper calls this 'totally disconnected'; we distinguish it from the
usual components-singletons convention and assume the exact clopen condition. -/
def ClopenSeparated (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ p q : X, p ≠ q → ∃ D : Set X, IsClopen D ∧ p ∈ D ∧ q ∉ D

/-- A retraction is an actual continuous map into the subspace A fixing A. -/
def IsRetract (A : Set X) : Prop :=
  ∃ r : X → A, Continuous r ∧ ∀ a : A, r a.1 = a

/-- Equality of the two classes on nonempty subsets, as in Theorem 2.4 and Q5.3. -/
def RetractClasses (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, A.Nonempty → (IsCSet A ↔ IsRetract A)

lemma singleton_retract (p : X) : IsRetract ({p} : Set X) := by
  let a : ({p} : Set X) := ⟨p,mem_singleton p⟩
  refine ⟨fun _ => a,continuous_const,?_⟩
  intro b
  apply Subtype.ext
  exact (mem_singleton_iff.mp b.2).symm

/-- Exact elementary equivalence, source Proposition 5.1 (1) iff (2). -/
theorem separated_iff_singletons (X : Type u) [TopologicalSpace X] :
    ClopenSeparated X ↔ ∀ p : X, IsCSet ({p} : Set X) := by
  constructor
  · intro h p y hy
    have hp : p ≠ y := by simpa [mem_singleton_iff,ne_comm] using hy
    obtain ⟨D,hD,hpD,hyD⟩ := h p y hp
    exact ⟨D,hD,singleton_subset_iff.mpr hpD,hyD⟩
  · intro h p q hpq
    have hq : q ∉ ({p} : Set X) := by simpa [mem_singleton_iff,ne_comm] using hpq
    obtain ⟨D,hD,hpD,hqD⟩ := h p q hq
    exact ⟨D,hD,hpD (mem_singleton p),hqD⟩

/-- Source Proposition 5.1, clopen separation implies every retract is a C-set.
Proved directly in the actual subtype topology; no metric assumption. -/
theorem retract_isCSet (hsep : ClopenSeparated X) {A : Set X} (hA : IsRetract A) : IsCSet A := by
  obtain ⟨r,hr,hfix⟩ := hA
  let r₀ : X → X := fun x => (r x).1
  have hcont : Continuous r₀ := continuous_subtype_val.comp hr
  have hfix₀ : ∀ x ∈ A, r₀ x = x := by
    intro x hx
    exact congrArg Subtype.val (hfix ⟨x,hx⟩)
  intro y hy
  have hyne : y ≠ r₀ y := by
    intro he
    apply hy
    rw [he]
    exact (r y).2
  obtain ⟨C,hC,hyC,hrC⟩ := hsep y (r₀ y) hyne
  let D := C \ r₀ ⁻¹' C
  have hD : IsClopen D := hC.diff (hC.preimage hcont)
  have hyD : y ∈ D := ⟨hyC,hrC⟩
  refine ⟨Dᶜ,hD.compl,?_,?_⟩
  · intro a ha hDa
    have haC : a ∈ C := hDa.1
    have hnot : r₀ a ∉ C := hDa.2
    exact hnot (by rw [hfix₀ a ha]; exact haC)
  · exact fun h => h hyD

theorem separated_iff_retracts_cset (X : Type u) [TopologicalSpace X] :
    ClopenSeparated X ↔ ∀ A : Set X, IsRetract A → IsCSet A := by
  constructor
  · intro h A hA
    exact retract_isCSet h hA
  · intro h
    apply (separated_iff_singletons X).mpr
    intro p
    exact h _ (singleton_retract p)

lemma classes_imply_separated (h : RetractClasses X) : ClopenSeparated X := by
  apply (separated_iff_singletons X).mpr
  intro p
  exact (h _ ⟨p,mem_singleton p⟩).mpr (singleton_retract p)

/-- A finite collection can be separated simultaneously from an outsider
by taking the finite union of individual clopen separators. -/
lemma finite_clopen_sep (hsep : ClopenSeparated X) (S : Finset X) (y : X) (hy : y ∉ S) :
    ∃ D : Set X, IsClopen D ∧ (↑S : Set X) ⊆ D ∧ y ∉ D := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,isClopen_empty,by simp,by simp⟩
  | @insert a S ha ih =>
    have hya : a ≠ y := by
      intro h; subst y
      exact hy (Finset.mem_insert_self _ _)
    have hyS : y ∉ S := fun h => hy (Finset.mem_insert_of_mem h)
    obtain ⟨C,hC,haC,hyC⟩ := hsep a y hya
    obtain ⟨D,hD,hSD,hyD⟩ := ih hyS
    refine ⟨C ∪ D,hC.union hD,?_,?_⟩
    · intro z hz
      change z ∈ insert a S at hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact Or.inl haC
      · exact Or.inr (hSD hz)
    · intro hz
      rcases hz with hz|hz
      · exact hyC hz
      · exact hyD hz

#print axioms cset_iff_intersection
#print axioms separated_iff_retracts_cset
#print axioms finite_clopen_sep
end ADM
