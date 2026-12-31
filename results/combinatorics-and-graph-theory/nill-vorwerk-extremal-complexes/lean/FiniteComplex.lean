import Evaluation
import Mathlib.Data.Finset.Powerset

namespace NV

open Finset

variable {V : Type*} [DecidableEq V]

/-- A finite abstract simplicial complex on vertex type V, including the empty face. -/
def IsComplex (Δ : Finset (Finset V)) : Prop :=
  ∅ ∈ Δ ∧ (∀ v : V, {v} ∈ Δ) ∧
  ∀ F ∈ Δ, ∀ G : Finset V, G ⊆ F → G ∈ Δ

/-- Facets are actual inclusion-maximal faces, not a separately stipulated list. -/
def IsFacet (Δ : Finset (Finset V)) (F : Finset V) : Prop :=
  F ∈ Δ ∧ ∀ H ∈ Δ, F ⊆ H → H = F

noncomputable def facets (Δ : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact Δ.filter (IsFacet Δ)

@[simp] lemma mem_facets (Δ : Finset (Finset V)) (F : Finset V) :
    F ∈ facets Δ ↔ IsFacet Δ F := by
  classical
  simp [facets, IsFacet, and_assoc]

/-- Pure dimension n-1 means there is a facet and every facet has n vertices. -/
def IsPure (Δ : Finset (Finset V)) (n : ℕ) : Prop :=
  (∃ F, IsFacet Δ F) ∧ ∀ F, IsFacet Δ F → F.card = n

/-- Exact source definition, restricted to meaningful natural parameters 0 ≤ k < n. -/
def IsExtremal (n k : ℕ) (Δ : Finset (Finset V)) : Prop :=
  k < n ∧ IsComplex Δ ∧ IsPure Δ n ∧
  (∀ F H, IsFacet Δ F → IsFacet Δ H → F ≠ H → (F ∩ H).card ≤ k) ∧
  (∀ F, IsFacet Δ F → ∀ G : Finset V, G ⊆ F → G.card = k →
    ∃ H, IsFacet Δ H ∧ H ≠ F ∧ F ∩ H = G)

/-- Generate the complex by taking the union of the powersets of the facets. -/
def closure (𝓕 : Finset (Finset V)) : Finset (Finset V) :=
  𝓕.biUnion Finset.powerset

@[simp] lemma mem_closure (𝓕 : Finset (Finset V)) (G : Finset V) :
    G ∈ closure 𝓕 ↔ ∃ F ∈ 𝓕, G ⊆ F := by
  simp [closure, Finset.mem_biUnion]

lemma closure_complex {𝓕 : Finset (Finset V)} (hne : 𝓕.Nonempty)
    (hcover : ∀ v : V, ∃ F ∈ 𝓕, v ∈ F) : IsComplex (closure 𝓕) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨F, hF⟩ := hne
    exact (mem_closure _ _).mpr ⟨F, hF, Finset.empty_subset _⟩
  · intro v
    obtain ⟨F, hF, hv⟩ := hcover v
    exact (mem_closure _ _).mpr ⟨F, hF, Finset.singleton_subset_iff.mpr hv⟩
  · intro F hF G hGF
    obtain ⟨H, hH, hFH⟩ := (mem_closure _ _).mp hF
    exact (mem_closure _ _).mpr ⟨H, hH, hGF.trans hFH⟩

/-- In a uniform family of finite sets, the inclusion-maximal faces are exactly its generators. -/
lemma closure_facet_iff {𝓕 : Finset (Finset V)} {n : ℕ}
    (hcard : ∀ F ∈ 𝓕, F.card = n) (F : Finset V) :
    IsFacet (closure 𝓕) F ↔ F ∈ 𝓕 := by
  constructor
  · rintro ⟨hF, hmax⟩
    obtain ⟨H, hH, hFH⟩ := (mem_closure _ _).mp hF
    have Hface := (mem_closure _ _).mpr ⟨H, hH, Finset.Subset.rfl⟩
    simpa [hmax H Hface hFH] using hH
  · intro hF
    refine ⟨(mem_closure _ _).mpr ⟨F, hF, Finset.Subset.rfl⟩, ?_⟩
    intro H hH hFH
    obtain ⟨J, hJ, hHJ⟩ := (mem_closure _ _).mp hH
    have hHJcard : H.card ≤ J.card := Finset.card_le_card hHJ
    rw [hcard J hJ, ← hcard F hF] at hHJcard
    exact (Finset.eq_of_subset_of_card_le hFH hHJcard).symm

lemma closure_facets {𝓕 : Finset (Finset V)} {n : ℕ} (hcard : ∀ F ∈ 𝓕, F.card = n) :
    facets (closure 𝓕) = 𝓕 := by
  ext F
  rw [mem_facets, closure_facet_iff hcard]

lemma closure_pure {𝓕 : Finset (Finset V)} {n : ℕ} (hne : 𝓕.Nonempty)
    (hcard : ∀ F ∈ 𝓕, F.card = n) : IsPure (closure 𝓕) n := by
  obtain ⟨F, hF⟩ := hne
  exact ⟨⟨F, (closure_facet_iff hcard F).mpr hF⟩,
    fun H hH => hcard H ((closure_facet_iff hcard H).mp hH)⟩

noncomputable def vertices (Δ : Finset (Finset V)) : Finset V := Δ.biUnion id

lemma vertices_all [Fintype V] {Δ : Finset (Finset V)} (h : IsComplex Δ) :
    vertices Δ = Finset.univ := by
  ext v
  simp only [vertices, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨{v}, h.2.1 v, Finset.mem_singleton_self v⟩

end NV
