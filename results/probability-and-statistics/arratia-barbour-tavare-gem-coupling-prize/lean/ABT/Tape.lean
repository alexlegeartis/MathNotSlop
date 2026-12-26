import ABT.Uniform

/-! The input space is a countable product of independent uniform pairs. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

abbrev Ω := ℕ → Box
instance tape : MeasureSpace Ω where
  volume := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure Box)

instance tapeProb : IsProbabilityMeasure (volume : Measure Ω) := by
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure Box))
  infer_instance

def push {X : Type*} (x : X) (w : ℕ → X) : ℕ → X
  | 0 => x
  | n+1 => w n

def tl {X : Type*} (w : ℕ → X) : ℕ → X := fun n ↦ w (n+1)
@[simp] lemma push_zero {X : Type*} (x : X) (w : ℕ → X) : push x w 0 = x := rfl
@[simp] lemma push_succ {X : Type*} (x : X) (w : ℕ → X) (n : ℕ) :
    push x w (n+1) = w n := rfl
@[simp] lemma tl_push {X : Type*} (x : X) (w : ℕ → X) : tl (push x w) = w := rfl

@[fun_prop] lemma meas_push {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    {x : α → X} {w : α → ℕ → X} (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun a ↦ push (x a) (w a)) := by
  apply measurable_pi_lambda
  rintro (_|n)
  · exact hx
  · exact (measurable_pi_apply n).comp hw

@[fun_prop] lemma meas_tl {X : Type*} [MeasurableSpace X] : Measurable (tl (X := X)) :=
  measurable_pi_lambda _ fun n ↦ measurable_pi_apply (n+1)

def prepend (z : Box × Ω) := push z.1 z.2

theorem prepend_preserving : MeasurePreserving prepend := by
  have hp : Measurable prepend := meas_push measurable_fst measurable_snd
  refine ⟨hp, ?_⟩
  apply Measure.eq_infinitePi (fun _ : ℕ ↦ (volume : Measure Box))
  intro s t ht
  rw [Measure.map_apply hp (MeasurableSet.pi (Finset.countable_toSet s) (fun i _ ↦ ht i))]
  let r := (s.erase 0).image Nat.pred
  have hr : ∀ i, i ∈ r ↔ i+1 ∈ s := by
    intro i
    simp only [r, Finset.mem_image, mem_erase]
    constructor
    · rintro ⟨j,⟨h,h'⟩,hj⟩
      rw [← hj, ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h)]
      exact h'
    · intro h; exact ⟨i+1,⟨by omega,h⟩,rfl⟩
  let a := if 0 ∈ s then t 0 else Set.univ
  have he : prepend ⁻¹' Set.pi (↑s) t = a ×ˢ Set.pi (↑r) (fun i ↦ t (i+1)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, hr, prepend]
    constructor
    · intro hz
      refine ⟨?_, fun i hi ↦ hz (i+1) hi⟩
      unfold a; split
      · exact hz 0 ‹_›
      · trivial
    · rintro ⟨ha,hb⟩ (_|i) hi
      · simpa [a,hi] using ha
      · exact hb i hi
  have he' : r.image Nat.succ = s.erase 0 := by
    ext i
    cases i <;> simp [hr]
  rw [he, Measure.volume_eq_prod, Measure.prod_prod]
  change volume a * (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure Box))
    (Set.pi (↑r) (fun i ↦ t (i+1))) = _
  rw [Measure.infinitePi_pi _ (fun i _ ↦ ht _)]
  have hprod : (∏ i ∈ r, volume (t (i+1))) = ∏ i ∈ s.erase 0, volume (t i) := by
    rw [← he', Finset.prod_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  rw [hprod]
  by_cases h : 0 ∈ s
  · simp only [a, if_pos h]; exact Finset.mul_prod_erase s (fun i ↦ volume (t i)) h
  · simp [a,h]

lemma fold_tape {f : Ω → ℝ} (hf : Integrable f) :
    (∫ w, f w) = ∫ p : Box, ∫ w : Ω, f (push p w) := by
  have h := prepend_preserving
  have hi := h.integrable_comp_of_integrable hf
  have eq : (∫ z, f (prepend z)) = ∫ w, f w := by
    rw [← integral_map h.measurable.aemeasurable (show AEStronglyMeasurable f
      (volume.map prepend) by rw [h.map_eq]; exact hf.aestronglyMeasurable), h.map_eq]
  rw [← eq]
  exact integral_prod (fun z ↦ f (prepend z)) hi

end ABT
