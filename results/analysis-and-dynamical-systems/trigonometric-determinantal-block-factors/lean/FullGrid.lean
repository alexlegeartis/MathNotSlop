module
public import Determinantal
@[expose] public section
open scoped ENNReal Matrix
open MeasureTheory Set Matrix
namespace TDBF
variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
variable {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Literal Z^(d+1) arbitrary finite-offset factor law. -/
theorem no_grid_factor (k d q : ℕ) (L : IIDLaw ν μ (Grid d))
    (a : Fin q→Grid d) (g : (Fin q→A)→Bool) (hg : Measurable g)
    (hPF : PartialFractionPole)
    (hR : ∀ s t : ℕ, BoundaryResolvent
      (L2 (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν)))))
    (hP : ∀ s t : ℕ, CompactPeripheralRoots
      (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν))))
    (hK : ∀ s t : ℕ, KernelPath
      (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν)))) :
    ¬ DPP μ (fun i ω=>g (fun j=>L.U (i+a j) ω)) (axisKernel (trig k)) := by
  apply no_dpp_factor k L q a g hg hPF hR hP hK
  intro i ω
  by_cases hi : i.2=0
  · left
    apply congrArg g
    funext j
    apply congrArg (fun p=>L.U p ω)
    apply Prod.ext
    · rfl
    · change i.2+(a j).2=(a j).2
      rw [hi,zero_add]
  · exact Or.inr hi

/-- Also handles equality in law directly: any factor realization
of the canonical process would satisfy its inclusion probabilities. -/
theorem no_grid_realization (k d q : ℕ) (η : Measure (Grid d→Bool))
    (hη : DPP η (fun i x=>x i) (axisKernel (trig k)))
    (L : IIDLaw ν μ (Grid d)) (a : Fin q→Grid d)
    (g : (Fin q→A)→Bool) (hg : Measurable g)
    (hPF : PartialFractionPole)
    (hR : ∀ s t : ℕ, BoundaryResolvent
      (L2 (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν)))))
    (hP : ∀ s t : ℕ, CompactPeripheralRoots
      (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν))))
    (hK : ∀ s t : ℕ, KernelPath
      (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν)))) :
    Measure.map (fun ω i=>g (fun j=>L.U (i+a j) ω)) μ ≠ η := by
  intro h
  let f := fun ω (i : Grid d)=>g (fun j=>L.U (i+a j) ω)
  have hf : Measurable f := measurable_pi_lambda _ fun i=>
    hg.comp (measurable_pi_lambda _ fun j=>L.measurableU _)
  apply no_grid_factor k d q L a g hg hPF hR hP hK
  intro n e he
  let E := {x : Grid d→Bool | ∀ j : Fin n,x (e j)=true}
  have hE : MeasurableSet E := by
    change MeasurableSet {x : Grid d→Bool | ∀ j : Fin n,x (e j)=true}
    rw [show {x : Grid d→Bool | ∀ j : Fin n,x (e j)=true} =
      ⋂ j : Fin n,(fun x : Grid d→Bool=>x (e j)) ⁻¹' {true} by ext x; simp]
    exact MeasurableSet.iInter fun j=>(measurable_pi_apply _) (measurableSet_singleton true)
  have hh := hη n e he
  change (η.real E:ℂ)=_ at hh
  rw [←h,MeasureTheory.measureReal_def,Measure.map_apply hf hE] at hh
  exact hh

#print axioms TDBF.no_grid_factor
#print axioms TDBF.no_grid_realization
end TDBF
