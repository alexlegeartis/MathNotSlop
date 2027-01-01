import Coupling

open BigOperators MeasureTheory Set Filter
namespace JuilletDiamond
noncomputable section
set_option linter.unusedSimpArgs false
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type} [Fintype I]

/-- Every finite measure supported on a fixed finite set is uniquely
determined by its masses at the points in that set. -/
theorem measure_eq_finset_of_singletons (μ ν : Measure ℝ) (F : Finset ℝ)
    (hμ : μ (↑F : Set ℝ)ᶜ = 0) (hν : ν (↑F : Set ℝ)ᶜ = 0)
    (hEq : ∀ a ∈ F, μ {a} = ν {a}) : μ = ν := by
  classical
  apply Measure.ext
  intro E hE
  let f : ℝ → Set ℝ := fun a => if a ∈ E then {a} else ∅
  have he : E ∩ (↑F : Set ℝ) = ⋃ a ∈ F, f a := by
    ext x
    simp only [mem_inter_iff, Finset.mem_coe, mem_iUnion]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨x,h2,by simp [f,h1]⟩
    · rintro ⟨a,ha,hx⟩
      by_cases h : a ∈ E
      · have hx' : x = a := by simpa [f,h] using hx
        subst a
        exact ⟨h,ha⟩
      · simp [f,h] at hx
  have hd : (↑F : Set ℝ).PairwiseDisjoint f := by
    intro a ha b hb hab
    change Disjoint (f a) (f b)
    by_cases h1 : a ∈ E <;> by_cases h2 : b ∈ E <;> simp [f,h1,h2,hab]
  have hm : ∀ b ∈ F, MeasurableSet (f b) := by
    intro b _
    unfold f
    split <;> simp
  rw [← measure_inter_conull hμ, ← measure_inter_conull hν, he,
      measure_biUnion_finset hd hm, measure_biUnion_finset hd hm]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : a ∈ E
  · simpa [f,h] using hEq a ha
  · simp [f,h]

theorem atomicLaw_support (v : I → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    atomicLaw v w ((↑(Finset.univ.image v) : Set ℝ)ᶜ) = 0 := by
  classical
  have hm := (Finset.finite_toSet (Finset.univ.image v)).measurableSet.compl
  rw [atomicLaw_apply v w hw hm]
  apply ENNReal.ofReal_eq_zero.mpr
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  have hi : v i ∈ Finset.univ.image v := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  simp [hi]

theorem atomicLaw_real_apply (v : I → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (atomicLaw v w).real E = ∑ i, if v i∈E then w i else 0 := by
  rw [measureReal_def, atomicLaw_apply v w hw hE]
  apply ENNReal.toReal_ofReal
  apply Finset.sum_nonneg
  intro i _
  split <;> simp [hw]

/-- Split any submeasure atom's mass proportionally among duplicate slots.
This handles x=y in Juillet's two-component mixtures without assuming
that the atoms are distinct. -/
def subWeights (v w : I → ℝ) (η : Measure ℝ) : I → ℝ :=
  fun i => w i / (atomicLaw v w).real {v i} * η.real {v i}

theorem atomWeights_le {η : Measure ℝ} (v : I → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hdom : η ≤ atomicLaw v w) :
    ∀ i, 0 ≤ subWeights v w η i ∧ subWeights v w η i ≤ w i := by
  letI : IsProbabilityMeasure (atomicLaw v w) :=
    atomicMeasure_probability v w hw hs
  intro i
  have hd : η.real {v i} ≤ (atomicLaw v w).real {v i} :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.le_iff'.mp hdom) _)
  have hn : 0 ≤ η.real {v i} := measureReal_nonneg
  have hm : 0 ≤ (atomicLaw v w).real {v i} := measureReal_nonneg
  unfold subWeights
  refine ⟨mul_nonneg (div_nonneg (hw i) hm) hn, ?_⟩
  by_cases hz : (atomicLaw v w).real {v i} = 0
  · simp [hz, hw]
  · calc
      _ ≤ (w i/(atomicLaw v w).real {v i}) * (atomicLaw v w).real {v i} :=
        mul_le_mul_of_nonneg_left hd (div_nonneg (hw i) hm)
      _ = w i := div_mul_cancel₀ _ hz

theorem subWeights_mass {η : Measure ℝ} (v : I → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hdom : η ≤ atomicLaw v w) (a : ℝ) :
    (atomicLaw v (subWeights v w η)).real {a} = η.real {a} := by
  classical
  letI : IsProbabilityMeasure (atomicLaw v w) := atomicMeasure_probability v w hw hs
  have hn : ∀ i, 0 ≤ subWeights v w η i := fun i => (atomWeights_le v w hw hs hdom i).1
  rw [atomicLaw_real_apply v _ hn (measurableSet_singleton a)]
  have he : (∑ i, if v i ∈ ({a} : Set ℝ) then subWeights v w η i else 0) =
     (∑ i, if v i ∈ ({a} : Set ℝ) then w i else 0) /
       (atomicLaw v w).real {a} * η.real {a} := by
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v i=a
    · simp [h,subWeights]
    · simp [h]
  -- Use the sum identity under the same point-mass expression.
  erw [he, ← atomicLaw_real_apply v w hw (measurableSet_singleton a)]
  by_cases hz : (atomicLaw v w).real {a} = 0
  · have hd : η.real {a} ≤ (atomicLaw v w).real {a} :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.le_iff'.mp hdom) _)
    have hzero : η.real {a} = 0 := le_antisymm (hz ▸ hd) measureReal_nonneg
    simp [hz,hzero]
  · rw [div_self hz, one_mul]

theorem subWeights_representation {η : Measure ℝ} (v : I → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hdom : η ≤ atomicLaw v w) :
    η = atomicLaw v (subWeights v w η) := by
  classical
  letI : IsProbabilityMeasure (atomicLaw v w) := atomicMeasure_probability v w hw hs
  have hηfin : IsFiniteMeasure η :=
    ⟨lt_of_le_of_lt ((Measure.le_iff'.mp hdom) univ) (measure_lt_top _ _)⟩
  have hn : ∀ i, 0 ≤ subWeights v w η i := fun i => (atomWeights_le v w hw hs hdom i).1
  have hsum : ∑ i, subWeights v w η i ≤ 1 := by
    rw [← hs]
    exact Finset.sum_le_sum (fun i _ => (atomWeights_le v w hw hs hdom i).2)
  have hfin : IsFiniteMeasure (atomicLaw v (subWeights v w η)) := by
    constructor
    rw [atomicLaw_apply v _ hn MeasurableSet.univ]
    simp
  letI : IsFiniteMeasure η := hηfin
  letI : IsFiniteMeasure (atomicLaw v (subWeights v w η)) := hfin
  apply measure_eq_finset_of_singletons η _ (Finset.univ.image v)
  · have hh := (Measure.le_iff'.mp hdom) ((↑(Finset.univ.image v) : Set ℝ)ᶜ)
    rw [atomicLaw_support v w hw] at hh
    exact le_antisymm hh bot_le
  · exact atomicLaw_support v _ hn
  · intro a _
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (subWeights_mass v w hw hs hdom a).symm

theorem weight_le_singleton_mass (v w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (i : I) :
    w i ≤ (atomicLaw v w).real {v i} := by
  rw [atomicLaw_real_apply v w hw (measurableSet_singleton _)]
  calc
    w i = (if v i ∈ ({v i}:Set ℝ) then w i else 0) := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun j : I => if v j ∈ ({v i}:Set ℝ) then w j else 0)
      (fun j _ => by split <;> simp [hw]) (Finset.mem_univ i)

/-- If a singleton's mass has not changed, the proportional split uses
all the original weights at that singleton. -/
theorem subWeights_full {η : Measure ℝ} (v w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i : I) (h : η.real {v i} = (atomicLaw v w).real {v i}) :
    subWeights v w η i = w i := by
  unfold subWeights
  rw [h]
  by_cases hz : (atomicLaw v w).real {v i}=0
  · have hwi : w i = 0 := le_antisymm (hz ▸ weight_le_singleton_mass v w hw i) (hw i)
    simp [hz,hwi]
  · exact div_mul_cancel₀ _ hz

#print axioms subWeights_representation
end
end JuilletDiamond

