import Mathlib.MeasureTheory.MeasurableSpace.Constructions
namespace CylinderHelp
variable {ι A Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite A] [MeasurableSpace Y]
theorem local_meas [Nonempty A] (s : Finset ι) (f : (ι → A) → Y)
    (h : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : Measurable f := by
  classical
  have ha : Nonempty A := inferInstance
  · let d := Classical.choice ha
    let cut : (ι → A) → (↥s → A) := fun x i => x i.val
    let lift : (↥s → A) → (ι → A) := fun w i => if hi : i ∈ s then w ⟨i,hi⟩ else d
    have hm : Measurable cut := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
    have eq : f = (f ∘ lift) ∘ cut := by
      funext x
      apply h
      intro i hi
      simp [lift, cut, hi]
    rw [eq]
    exact (measurable_of_finite (f ∘ lift)).comp hm
theorem union_meas {κ Ω : Type*} [Countable κ] [MeasurableSpace Ω]
    (p : κ → Ω → Prop) (h : ∀ k, MeasurableSet {x | p k x}) :
    MeasurableSet {x | ∃ k, p k x} := by
  have e : {x | ∃ k, p k x} = ⋃ k, {x | p k x} := by ext; simp
  rw [e]
  exact MeasurableSet.iUnion h
end CylinderHelp
