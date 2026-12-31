import QuotientAction

noncomputable section
namespace MaximalNorm

open scoped Quaternion

variable {E Z B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B]

lemma quotient_separable (d : ComparisonData E Z B)
    (hFred : SSParametrix Z) (hFS : FiniteSpectrumLaw B) :
    TopologicalSpace.IsSeparable (Set.range (quotientVal d)) := by
  haveI : FiniteDimensional ℝ ℍ :=
    FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
      Quaternion.linearIsometryEquivTuple.injective
  have h : TopologicalSpace.IsSeparable (Set.range (realVal d)) :=
    (TopologicalSpace.isSeparable_univ_iff.2 (inferInstance : TopologicalSpace.SeparableSpace ℍ)).mono (Set.subset_univ _)
  obtain ⟨D,hD,hDc,hDd⟩ := h.exists_countable_dense_subset
  classical
  let L (y : ℍ) : G E := if h : y ∈ Set.range (realVal d) then Classical.choose h else 1
  have hL (y : ℍ) (hy : y ∈ D) : realVal d (L y)=y := by
    dsimp [L]
    rw [dif_pos (hD hy)]
    exact Classical.choose_spec (hD hy)
  refine ⟨(fun y => quotientVal d (L y)) '' D,hDc.image _,?_⟩
  rintro _ ⟨g,rfl⟩
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨q,hq,hnear⟩ := Metric.mem_closure_iff.1 (hDd ⟨g,rfl⟩) (ε/5) (by positivity)
  refine ⟨quotientVal d (L q),⟨q,hq,rfl⟩,?_⟩
  rw [dist_eq_norm] at hnear ⊢
  have hh := quotientVal_lipschitz d hFred hFS g (L q)
  rw [hL q hq] at hh
  linarith

lemma quotient_small_lift (d : ComparisonData E Z B) (T : COp Z) (ε:ℝ)
    (h : ‖d.pi T‖ < ε) : ∃ A ∈ (Approximable : Set (COp Z)), ‖T-A‖ < ε := by
  rw [d.pi_norm] at h
  have hne : {r : ℝ | ∃ A ∈ (Approximable : Set (COp Z)), r=‖T-A‖}.Nonempty := by
    refine ⟨‖T‖,0,subset_closure ?_,by rw [sub_zero]⟩
    change FiniteDimensional ℂ (LinearMap.range (0 : Z →ₗ[ℂ] Z))
    rw [LinearMap.range_zero]
    infer_instance
  obtain ⟨r,⟨A,hA,rfl⟩,hr⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨A,hA,hr⟩

/-- Countable lifting in the approximable quotient, from the exact quotient norm. -/
theorem complex_image_separable (d : ComparisonData E Z B)
    (hQ : TopologicalSpace.IsSeparable (Set.range (quotientVal d)))
    (hA : TopologicalSpace.IsSeparable (Approximable : Set (COp Z))) :
    TopologicalSpace.IsSeparable (Set.range (complexVal d)) := by
  obtain ⟨D,hD,hDc,hDd⟩ := hQ.exists_countable_dense_subset
  obtain ⟨A,hA,hAc,hAd⟩ := hA.exists_countable_dense_subset
  classical
  let L (y : B) : G E := if h : y ∈ Set.range (quotientVal d) then Classical.choose h else 1
  have hL (y : B) (hy : y ∈ D) : quotientVal d (L y)=y := by
    dsimp [L]
    rw [dif_pos (hD hy)]
    exact Classical.choose_spec (hD hy)
  refine ⟨(fun y : B × COp Z => complexVal d (L y.1) + y.2) '' (D ×ˢ A),
    (hDc.prod hAc).image _,?_⟩
  rintro _ ⟨g,rfl⟩
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨b,hb,hbnear⟩ := Metric.mem_closure_iff.1
    (hDd ⟨g,rfl⟩) (ε/2) (by positivity)
  have hh : ‖d.pi (complexVal d g - complexVal d (L b))‖ < ε/2 := by
    rw [map_sub]
    change ‖quotientVal d g - quotientVal d (L b)‖ < ε/2
    rw [hL b hb]
    simpa [dist_eq_norm] using hbnear
  obtain ⟨a,ha,hanear⟩ := quotient_small_lift d _ _ hh
  obtain ⟨a',ha',hnear⟩ := Metric.mem_closure_iff.1 (hAd ha) (ε/2) (by positivity)
  refine ⟨complexVal d (L b)+a',⟨(b,a'),⟨hb,ha'⟩,rfl⟩,?_⟩
  rw [dist_eq_norm] at hnear ⊢
  have he : complexVal d g - (complexVal d (L b)+a') =
      (complexVal d g-complexVal d (L b)-a)+(a-a') := by abel
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem isometry_norm_separable (d : ComparisonData E Z B)
    (hFred : SSParametrix Z) (hFS : FiniteSpectrumLaw B)
    (hA : TopologicalSpace.IsSeparable (Approximable : Set (COp Z))) :
    TopologicalSpace.IsSeparable (Isometries (referenceNorm : EqNorm E)) := by
  have h := complex_image_separable d (quotient_separable d hFred hFS) hA
  obtain ⟨D,hD,hDc,hDd⟩ := h.exists_countable_dense_subset
  classical
  let L (y : COp Z) : G E := if h : y ∈ Set.range (complexVal d) then Classical.choose h else 1
  have hL (y : COp Z) (hy : y ∈ D) : complexVal d (L y)=y := by
    dsimp [L]
    rw [dif_pos (hD hy)]
    exact Classical.choose_spec (hD hy)
  refine ⟨(fun y => isoVal referenceNorm (L y)) '' D,hDc.image _,?_⟩
  rw [isometries_eq_range]
  rintro _ ⟨g,rfl⟩
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨T,hT,hnear⟩ := Metric.mem_closure_iff.1
    (hDd ⟨g,rfl⟩) ε hε
  refine ⟨isoVal referenceNorm (L T),⟨T,hT,rfl⟩,?_⟩
  rw [dist_eq_norm] at hnear ⊢
  rw [← d.cx_norm (_-_),map_sub]
  change ‖complexVal d g-complexVal d (L T)‖ < ε
  rw [hL T hT]
  exact hnear

end MaximalNorm

