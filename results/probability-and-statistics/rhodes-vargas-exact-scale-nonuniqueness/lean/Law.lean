import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory
set_option linter.unusedSectionVars false
namespace RV.Law
variable {A B C D E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D] [MeasurableSpace E]
variable (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
  [SFinite a] [SFinite b] [SFinite c] [SFinite d]
lemma pair {f : A → C} {g : B → D} (hf : Measurable f) (hg : Measurable g) :
    (a.prod b).map (Prod.map f g) = (a.map f).prod (b.map g) :=
  (Measure.map_prod_map a b hf hg).symm
lemma assoc : ((a.prod b).prod c).map (fun x => (x.1.1,x.1.2,x.2)) = a.prod (b.prod c) :=
  (measurePreserving_prodAssoc a b c).map_eq
lemma unassoc : (a.prod (b.prod c)).map (fun x => ((x.1,x.2.1),x.2.2)) = (a.prod b).prod c := by
  rw [← assoc a b c, Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map id ((a.prod b).prod c) = (a.prod b).prod c
  exact Measure.map_id
lemma shuffle :
    ((a.prod b).prod (c.prod d)).map (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2))) =
      (a.prod c).prod (b.prod d) := by
  let f : (A × B) × C → (A × C) × B := fun x => ((x.1.1,x.2),x.1.2)
  have F : ((a.prod b).prod c).map f = (a.prod c).prod b := by
    calc
      _ = (((a.prod b).prod c).map (fun x => (x.1.1,x.1.2,x.2)) |>.map
          (Prod.map id Prod.swap) |>.map (fun x => ((x.1,x.2.1),x.2.2))) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = _ := by rw [assoc, pair _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap, unassoc]
  calc
    _ = (((a.prod b).prod (c.prod d)).map (fun x => ((x.1,x.2.1),x.2.2)) |>.map
        (Prod.map f id) |>.map (fun x => (x.1.1,x.1.2,x.2))) := by
      have hf : Measurable f := by unfold f; fun_prop
      rw [Measure.map_map (by fun_prop) (hf.prodMap measurable_id), Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      have hf : Measurable f := by unfold f; fun_prop
      rw [unassoc, pair _ _ hf measurable_id, F, Measure.map_id, assoc]
lemma push {f : A → B} {g : B → E} (hf : Measurable f) (hg : Measurable g)
    (e : a.map f = b) : a.map (g ∘ f) = b.map g := by rw [← Measure.map_map hg hf,e]
end RV.Law
