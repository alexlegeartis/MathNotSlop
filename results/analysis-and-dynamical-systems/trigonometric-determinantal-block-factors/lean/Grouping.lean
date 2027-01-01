module
public import Mathlib.MeasureTheory.Constructions.Pi
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set
namespace TDBF
variable {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

/-- The finite product law in rectangular block coordinates, proved by
flattening rectangles, not assuming any independence of overlapping windows. -/
theorem pi_group (n t : ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (_:Fin n) (_:Fin t)=>A))
      (Measure.pi (fun _ : Sigma (fun _ : Fin n=>Fin t)=>ν))
      (Measure.pi (fun _ : Fin n=>Measure.pi (fun _ : Fin t=>ν))) := by
  let e := MeasurableEquiv.piCurry (fun (_:Fin n) (_:Fin t)=>A)
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable,(Measure.pi_eq (fun s hs=>?_)).symm⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi countable_univ fun i _=>hs i)]
  have he : e.symm ⁻¹' (univ.pi s) =
      univ.pi (fun i : Fin n=>univ.pi (fun j : Fin t=>s ⟨i,j⟩)) := by
    ext x
    simp [e,Set.mem_pi]
    constructor
    · intro h i j; exact h ⟨i,j⟩
    · rintro h ⟨i,j⟩; exact h i j
  rw [he,Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun q : Sigma (fun _ : Fin n=>Fin t)=>ν (s q))).symm

theorem padded_step (s k : ℕ) :
    ∃ t : ℕ, 0<t ∧ s≤t ∧ (k=0 ∨ k∣t) := by
  cases k with
  | zero => exact ⟨s+1,by omega,by omega,Or.inl rfl⟩
  | succ k =>
    refine ⟨(k+1)*(s+1),Nat.mul_pos (by omega) (by omega),?_,Or.inr ⟨s+1,rfl⟩⟩
    rw [Nat.succ_mul]
    omega

def paddedProbe {A B : Type*} {s t : ℕ} (h : s≤t) (f : (Fin s→A)→B)
    (x : Fin t→A) : B := f (fun i=>x (Fin.castLE h i))
theorem padded_measurable {B : Type*} [MeasurableSpace B] {s t : ℕ} (h : s≤t)
    {f : (Fin s→A)→B} (hf : Measurable f) :
    Measurable (paddedProbe h f) := hf.comp (measurable_pi_lambda _ fun _=>measurable_pi_apply _)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The usual finite-dimensional distribution definition of iid, using
arbitrary rectangular finite families of distinct sites (t=1 is enough). -/
structure IIDLaw (I : Type*) where
  U : I→Ω→A
  measurableU : ∀ i, Measurable (U i)
  joint : ∀ n t : ℕ, ∀ h : Sigma (fun _ : Fin n=>Fin t)→I,
    Function.Injective h →
    Measure.map (fun ω i=>U (h i) ω) μ =
      Measure.pi (fun _=>ν)

variable {μ ν}
theorem IIDLaw.grouped {I : Type*} (L : IIDLaw ν μ I) (n t : ℕ)
    (h : Sigma (fun _ : Fin n=>Fin t)→I) (hh : Function.Injective h) :
    Measure.map (fun ω (i : Fin n) (j : Fin t)=>L.U (h ⟨i,j⟩) ω) μ =
      Measure.pi (fun _ : Fin n=>Measure.pi (fun _ : Fin t=>ν)) := by
  let e := MeasurableEquiv.piCurry (fun (_:Fin n) (_:Fin t)=>A)
  let a := fun ω (q : Sigma (fun _ : Fin n=>Fin t))=>L.U (h q) ω
  have ha : Measurable a := measurable_pi_lambda _ fun i=>L.measurableU (h i)
  change Measure.map (e ∘ a) μ=_
  rw [←Measure.map_map e.measurable ha,L.joint n t h hh]
  exact (pi_group ν n t).map_eq

#print axioms TDBF.pi_group
#print axioms TDBF.IIDLaw.grouped
end TDBF
