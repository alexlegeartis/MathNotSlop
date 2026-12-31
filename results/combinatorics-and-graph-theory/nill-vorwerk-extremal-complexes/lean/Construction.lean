import FiniteComplex

namespace NV

open Polynomial Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n k : ℕ}

/-- The actual finite set of evaluation facets. -/
noncomputable def generators (a : Fin n ↪ K) (k : ℕ) : Finset (Finset (Fin n × K)) :=
  Finset.univ.image (facet (k := k) a)

@[simp] lemma mem_generators (a : Fin n ↪ K) (k : ℕ) (F : Finset (Fin n × K)) :
    F ∈ generators a k ↔ ∃ f : P K k, facet a f = F := by
  simp [generators]

lemma generators_nonempty (a : Fin n ↪ K) (k : ℕ) : (generators a k).Nonempty :=
  ⟨facet a (const k 0), (mem_generators _ _ _).mpr ⟨const k 0, rfl⟩⟩

lemma generators_card_faces (a : Fin n ↪ K) (k : ℕ) (F : Finset (Fin n × K))
    (hF : F ∈ generators a k) : F.card = n := by
  obtain ⟨f, rfl⟩ := (mem_generators _ _ _).mp hF
  exact facet_card a f

lemma generators_cover (a : Fin n ↪ K) (k : ℕ) (v : Fin n × K) :
    ∃ F ∈ generators a k, v ∈ F := by
  refine ⟨facet a (const k v.2), (mem_generators _ _ _).mpr ⟨const k v.2, rfl⟩, ?_⟩
  simp

noncomputable def evaluationComplex (a : Fin n ↪ K) (k : ℕ) : Finset (Finset (Fin n × K)) :=
  closure (generators a k)

lemma evaluation_isComplex (a : Fin n ↪ K) (k : ℕ) : IsComplex (evaluationComplex a k) :=
  closure_complex (generators_nonempty a k) (generators_cover a k)

lemma evaluation_facets (a : Fin n ↪ K) (k : ℕ) : facets (evaluationComplex a k) = generators a k :=
  closure_facets (generators_card_faces a k)

lemma evaluation_isFacet (a : Fin n ↪ K) (k : ℕ) (F : Finset (Fin n × K)) :
    IsFacet (evaluationComplex a k) F ↔ ∃ f : P K k, facet a f = F := by
  rw [← mem_facets, evaluation_facets, mem_generators]

lemma evaluation_pure (a : Fin n ↪ K) (k : ℕ) : IsPure (evaluationComplex a k) n :=
  closure_pure (generators_nonempty a k) (generators_card_faces a k)

/-- The exact extremal conditions on actual maximal faces; no restriction on k besides k<n. -/
theorem evaluation_extremal (a : Fin n ↪ K) (hkn : k < n) :
    IsExtremal n k (evaluationComplex a k) := by
  refine ⟨hkn, evaluation_isComplex a k, evaluation_pure a k, ?_, ?_⟩
  · intro F H hF hH hne
    obtain ⟨f, rfl⟩ := (evaluation_isFacet a k F).mp hF
    obtain ⟨g, rfl⟩ := (evaluation_isFacet a k H).mp hH
    have hfg : f ≠ g := fun h => hne (congrArg (facet a) h)
    rw [intersection_card]
    exact agree_le a hfg
  · intro F hF G hG hcard
    obtain ⟨f, rfl⟩ := (evaluation_isFacet a k F).mp hF
    obtain ⟨g, hgf, hFG⟩ := exact_intersection a f G hG hcard
    exact ⟨facet a g, (evaluation_isFacet _ _ _).mpr ⟨g, rfl⟩,
      fun h => hgf (facet_injective a hkn h), hFG⟩

/-- Exact vertex count, including absence of ghost vertices. -/
theorem evaluation_vertex_count (a : Fin n ↪ K) (k : ℕ) :
    (vertices (evaluationComplex a k)).card = n * Fintype.card K := by
  rw [vertices_all (evaluation_isComplex a k), Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Exact number of inclusion-maximal faces, not just of labels. -/
theorem evaluation_facet_count (a : Fin n ↪ K) (hkn : k < n) :
    (facets (evaluationComplex a k)).card = Fintype.card K ^ (k+1) := by
  rw [evaluation_facets, generators, Finset.card_image_of_injective _ (facet_injective a hkn),
    Finset.card_univ, polyCard]

/-- This implements the full construction for any finite field large enough for n coordinates. -/
theorem exists_for_finite_field (hkn : k < n) (hsize : n ≤ Fintype.card K) :
    ∃ Δ : Finset (Finset (Fin n × K)), IsExtremal n k Δ ∧
      (vertices Δ).card = n * Fintype.card K ∧
      (facets Δ).card = Fintype.card K ^ (k+1) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card K by simpa using hsize)
  exact ⟨evaluationComplex a k, evaluation_extremal a hkn,
    evaluation_vertex_count a k, evaluation_facet_count a hkn⟩

end NV
