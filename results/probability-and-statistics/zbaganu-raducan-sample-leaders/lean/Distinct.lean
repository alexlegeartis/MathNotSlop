import Sections
open MeasureTheory Set Filter Finset Function
open scoped ENNReal
namespace ZR
noncomputable section
variable {X : Type*} [MeasurableSpace X] (O : MOrder X) (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
include O
lemma diagonal_meas : MeasurableSet {z : X×X | z.1=z.2} := by
  rw [show {z : X×X | z.1=z.2} = {z | O.rel z.1 z.2} ∩ Prod.swap ⁻¹' {z | O.rel z.1 z.2} by
    ext z; change z.1=z.2 ↔ O.rel z.1 z.2 ∧ O.rel z.2 z.1; exact ⟨fun h=>⟨by rw [h]; exact O.refl _,by rw [h]; exact O.refl _⟩,fun h=>O.antisymm h.1 h.2⟩]
  exact O.meas.inter (measurable_swap O.meas)
lemma diagonal_null : (μ.prod μ) {z : X×X | z.1=z.2}=0 := by
  rw [Measure.prod_apply (diagonal_meas O)]
  have E (x : X) : Prod.mk x ⁻¹' {z : X×X | z.1=z.2}={x} := by ext y; simp [eq_comm]
  simp [E]
lemma pair_null {n : ℕ} {i j : Fin n} (hij : i≠j) : iid μ n {v | v i=v j}=0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases n with
    | zero => exact (hij (by apply Fin.ext; omega)).elim
    | succ n =>
      have H := (pair_mp μ hij).measure_preimage (diagonal_meas O).nullMeasurableSet
      exact H.trans (diagonal_null O μ)
lemma inj_ae (n : ℕ) : ∀ᵐ v ∂iid μ n, Function.Injective v := by
  have H (i j : Fin n) : ∀ᵐ v ∂iid μ n, v i=v j → i=j := by
    by_cases h : i=j
    · exact Filter.Eventually.of_forall fun _ _=>h
    · have E : ∀ᵐ v ∂iid μ n,v i≠v j := by
        rw [ae_iff]; simpa only [not_not] using pair_null O μ h
      filter_upwards [E] with v hv
      exact fun he=>(hv he).elim
  exact ((ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => H i j)).mono fun v hv i j=>hv i j
lemma event_sum {n : ℕ} {I : Type*} [Fintype I] (E : I→Set (Fin n→X))
    (hm : ∀ i, MeasurableSet (E i))
    (uniq : ∀ v : Fin n→X, Function.Injective v → ∀ i j, v∈E i→v∈E j→i=j) :
    (iid μ n).real (⋃ i,E i)=∑ i,(iid μ n).real (E i) := by
  classical
  have hnull := ae_iff.mp (inj_ae O μ n)
  have H : Set.Pairwise (↑(Finset.univ : Finset I)) (AEDisjoint (iid μ n) on E) := by
    intro i hi j hj hij
    exact measure_mono_null (fun v hv hinj=>hij (uniq v hinj i j hv.1 hv.2)) hnull
  simpa using measureReal_biUnion_finset₀ H (fun i _=>(hm i).nullMeasurableSet)
end
end ZR
