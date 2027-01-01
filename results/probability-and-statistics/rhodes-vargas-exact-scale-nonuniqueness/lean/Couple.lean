import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory
namespace RV
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
def GlueInput (P : Measure A) (Q : Measure B) (f : A → C) (g : B → C) : Prop :=
  P.map f = Q.map g → ∃ J : Measure (A × B), IsProbabilityMeasure J ∧
    J.map Prod.fst = P ∧ J.map Prod.snd = Q ∧ ∀ᵐ z ∂J, f z.1 = g z.2
lemma separated_laws {P : Measure A} {Q : Measure B} {f : A → C} {g : B → C}
    (glue : GlueInput P Q f g) {U : A → Prop} {V : B → Prop}
    (hU : ∀ᵐ a ∂P, U a) (hV : ∀ᵐ b ∂Q, V b)
    (sep : ∀ a b, U a → V b → f a ≠ g b) : P.map f ≠ Q.map g := by
  intro eq
  obtain ⟨J,hJ,hp,hq,hfg⟩ := glue eq
  rw [← hp] at hU
  rw [← hq] at hV
  obtain ⟨z,⟨hu,hv⟩,e⟩ := (((ae_of_ae_map measurable_fst.aemeasurable hU).and
    (ae_of_ae_map measurable_snd.aemeasurable hV)).and hfg).exists
  exact sep _ _ hu hv e
end RV
