module
public import Columns
public import BlockLaw
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set Finset
namespace TDBF
variable {A Ω J : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
variable {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every finite list of offsets in Z × J uses finitely many transverse
coordinates, and every first-coordinate offset lies in a fixed interval.
These choices are independent of the output site. -/
theorem offset_encoding {q : ℕ} (a : Fin q→ℤ×J) :
    ∃ (R s : ℕ) (e : Fin s→J) (b : Fin q→Fin (2*R+1)) (c : Fin q→Fin s),
      Function.Injective e ∧ ∀ j, (b j).val-(R:ℤ)=(a j).1 ∧ e (c j)=(a j).2 := by
  classical
  let S := (Finset.univ : Finset (Fin q)).image (fun j=>(a j).2)
  let s := Fintype.card ↥S
  let f : Fin s ≃ ↥S := (Fintype.equivFin ↥S).symm
  let e : Fin s→J := fun i=>(f i).val
  let c : Fin q→Fin s := fun j=>f.symm ⟨(a j).2,Finset.mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  let R := (Finset.univ : Finset (Fin q)).sup (fun j=>(a j).1.natAbs)
  have hR (j : Fin q) : (a j).1.natAbs≤R := Finset.le_sup (f:=fun j=>(a j).1.natAbs) (mem_univ j)
  have hb (j : Fin q) : 0≤(a j).1+(R:ℤ) ∧ (a j).1+(R:ℤ)<(2*R+1:ℕ) := by
    have hh := hR j
    omega
  let b : Fin q→Fin (2*R+1) := fun j=>⟨((a j).1+(R:ℤ)).toNat,by have hh:=hb j; omega⟩
  refine ⟨R,s,e,b,c,?_,?_⟩
  · intro i j h
    exact f.injective (Subtype.ext h)
  · intro j
    constructor
    · change (((a j).1+(R:ℤ)).toNat:ℤ)-(R:ℤ)=(a j).1
      have hh := (hb j).1
      omega
    · simp [e,c]

/-- The actual axis restriction of an arbitrary finite-window factor
cannot have the prescribed run law. No shape restriction on the window. -/
theorem no_axis_block (L : IIDLaw ν μ (ℤ×J)) (k q : ℕ)
    (a : Fin q→ℤ×J) (g : (Fin q→A)→Bool) (hg : Measurable g)
    (hPF : PartialFractionPole)
    (hR : ∀ s t : ℕ, BoundaryResolvent
      (L2 (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν)))))
    (hP : ∀ s t : ℕ, CompactPeripheralRoots
      (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν))))
    (hK : ∀ s t : ℕ, KernelPath
      (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν)))) :
    ¬ RunMatches (μ:=μ) k (fun i ω=>g (fun j=>L.U (i+(a j).1,(a j).2) ω)) := by
  obtain ⟨R,s,e,b,c,he,hbc⟩ := offset_encoding a
  let f : ℤ×Fin s→ℤ×J := fun p=>(p.1-(R:ℤ),e p.2)
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := he (congrArg Prod.snd h)
    change u=v at h2
    subst v
    have h3 : i=j := by change i-(R:ℤ)=j-(R:ℤ) at h1; omega
    subst j
    rfl
  let L' := L.columns s f hf
  let g' : (Fin (2*R+1)→Fin s→A)→Bool := fun x=>g (fun j=>x (b j) (c j))
  have hg' : Measurable g' := hg.comp (measurable_pi_lambda _ fun j=>
    (measurable_pi_apply _).comp (measurable_pi_apply _))
  have eq : (fun i ω=>g' (fun j=>L'.U (i+j.val) ω)) =
      (fun i ω=>g (fun j=>L.U (i+(a j).1,(a j).2) ω)) := by
    funext i ω
    apply congrArg g
    funext j
    change L.U (i+(b j).val-(R:ℤ),e (c j)) ω=L.U (i+(a j).1,(a j).2) ω
    rw [(hbc j).2,add_sub_assoc,(hbc j).1]
  rw [←eq]
  exact no_block_run L' k (2*R+1) g' hg' hPF (hR s) (hP s) (hK s)

#print axioms TDBF.offset_encoding
#print axioms TDBF.no_axis_block
end TDBF
