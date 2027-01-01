import Couple
open MeasureTheory
namespace RV
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
lemma separated_positive_mass {P : Measure A} {Q : Measure B} {f : A → C} {g : B → C}
    (glue : GlueInput P Q f g) {U : A → Prop} {V W : B → Prop}
    (hU : ∀ᵐ a ∂P, U a) (hV : ∀ᵐ b ∂Q, V b)
    (mw : MeasurableSet {b | W b}) (hw : Q {b | W b} ≠ 0)
    (sep : ∀ a b, U a → V b → W b → f a ≠ g b) : P.map f ≠ Q.map g := by
  intro eq
  obtain ⟨J,hJ,hp,hq,hfg⟩ := glue eq
  rw [← hp] at hU
  rw [← hq] at hV hw
  have H : ∀ᵐ z ∂J, ¬ W z.2 := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hU,
      ae_of_ae_map measurable_snd.aemeasurable hV,hfg] with z u v e w
    exact sep _ _ u v w e
  rw [Measure.map_apply measurable_snd mw] at hw
  apply hw
  simpa only [ae_iff,not_not,Set.preimage_ofPred_eq] using H
end RV
