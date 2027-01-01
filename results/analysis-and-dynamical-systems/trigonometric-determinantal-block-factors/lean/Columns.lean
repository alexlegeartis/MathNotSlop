module
public import Grouping
@[expose] public section
open MeasureTheory
namespace TDBF
variable {A Ω I J : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
noncomputable def IIDLaw.columns (L : IIDLaw ν μ I) (s : ℕ) (g : J × Fin s → I)
    (hg : Function.Injective g) : IIDLaw (Measure.pi (fun _ : Fin s => ν)) μ J where
  U j ω a := L.U (g (j,a)) ω
  measurableU j := measurable_pi_lambda _ fun a => L.measurableU _
  joint n t h hh := by
    let B := Sigma (fun _ : Fin n => Fin t)
    let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
    let k : Sigma (fun _ : Fin (Fintype.card B) => Fin s) → I :=
      fun q => g (h (e q.1),q.2)
    have inj : Function.Injective k := by
      rintro ⟨i,a⟩ ⟨j,b⟩ eq
      have E : (h (e i),a) = (h (e j),b) := hg eq
      have h1 := e.injective (hh (congrArg Prod.fst E))
      have h2 : a=b := congrArg Prod.snd E
      subst j; subst b; rfl
    let m := MeasurableEquiv.piCongrLeft (fun _ : B => Fin s → A) e
    let f := fun ω (i : Fin (Fintype.card B)) (a : Fin s) => L.U (k ⟨i,a⟩) ω
    have H : Measurable f := measurable_pi_lambda _ fun i =>
      measurable_pi_lambda _ fun a => L.measurableU _
    have E : (fun ω (i : B) (a : Fin s) => L.U (g (h i,a)) ω) = m ∘ f := by
      funext ω i a
      obtain ⟨j,rfl⟩ := e.surjective i
      simp [m,f,k,MeasurableEquiv.coe_piCongrLeft]
    rw [E,← Measure.map_map m.measurable H]
    unfold f
    rw [L.grouped _ _ k inj]
    exact (measurePreserving_piCongrLeft (fun _ : B => Measure.pi (fun _ : Fin s => ν)) e).map_eq
end TDBF
