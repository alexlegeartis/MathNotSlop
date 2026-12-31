import BlockProcess
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Algebra.Group.Fin.Basic
open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal BigOperators
namespace BinaryTwoBlock
section CompactHaar
variable (G : Type*) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

def wholeCompact : PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
noncomputable def normHaar : Measure G := addHaarMeasure (wholeCompact G)
instance normHaar_prob : IsProbabilityMeasure (normHaar G) := by
  constructor
  exact addHaarMeasure_self (K₀:=wholeCompact G)
instance normHaar_inv : IsAddLeftInvariant (normHaar G) := by
  unfold normHaar; infer_instance

theorem normHaar_unique (ν : Measure G) [IsProbabilityMeasure ν] [IsAddLeftInvariant ν] :
    ν=normHaar G := by
  symm
  apply (addHaarMeasure_eq_iff (wholeCompact G) ν).mpr
  exact measure_univ

variable {H : Type*} [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H] [CompactSpace H] [SecondCountableTopology H]

theorem normHaar_map (f : G→+H) (hf : Measurable f) (hs : Surjective f) :
    MeasurePreserving f (normHaar G) (normHaar H) := by
  refine ⟨hf,?_⟩
  letI : IsProbabilityMeasure ((normHaar G).map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsAddLeftInvariant ((normHaar G).map f) := isAddLeftInvariant_map (μ:=normHaar G) f.toAddHom hf hs
  exact normHaar_unique H _

end CompactHaar

-- A finite modular alphabet is a compact discrete additive group.
variable (n : ℕ) [NeZero n]

noncomputable def haarInput : Measure (Seq (Fin n)) := normHaar (Seq (Fin n))
instance haarInput_prob : IsProbabilityMeasure (haarInput n) := by unfold haarInput; infer_instance
instance uniformFin_inv : IsAddLeftInvariant (uniformFin n) := by unfold uniformFin; infer_instance

theorem haar_stationary : Stationary (haarInput n) := by
  intro k
  let f : Seq (Fin n)→+Seq (Fin n) := {toFun:=seqShift k,map_zero':=rfl,map_add':=fun _ _=>rfl}
  have hf : Measurable f := measurable_seqShift k
  have hsurj : Surjective f := by
    intro x
    refine ⟨seqShift (-k) x,?_⟩
    funext j
    change x (j+k+-k)=x j
    simp
  exact normHaar_map _ f hf hsurj

theorem haar_finite_marginals (I : Type) [Fintype I] (e : I ↪ ℤ) :
    MeasurePreserving (fun x : Seq (Fin n)=>x ∘ e) (haarInput n) (iid (uniformFin n) I) := by
  classical
  let f : Seq (Fin n)→+(I→Fin n) := {toFun:=fun x=>x ∘ e,map_zero':=rfl,map_add':=fun _ _=>rfl}
  have hf : Measurable f := by
    change Measurable (fun x : Seq (Fin n)=>x ∘ e)
    exact measurable_pi_lambda _ fun i=>measurable_pi_apply (e i)
  have hsurj : Surjective f := by
    intro x
    let y : Seq (Fin n) := fun j=>if h : ∃ i,e i=j then x (Classical.choose h) else 0
    refine ⟨y,?_⟩
    funext i
    change y (e i)=x i
    unfold y
    have hex : ∃ j,e j=e i := ⟨i,rfl⟩
    rw [dif_pos hex]
    exact congrArg x (e.injective (Classical.choose_spec hex))
  have h := normHaar_map _ f hf hsurj
  have he : iid (uniformFin n) I=normHaar (I→Fin n) := by
    unfold iid
    exact normHaar_unique _ _
  rw [he]
  exact h

-- Extend sequences from a specified subset by the zero of the modular alphabet.
noncomputable def fillSubset (D : Set ℤ) (x : D→Fin n) : Seq (Fin n) := by
  classical
  exact fun j=>if h : j∈D then x ⟨j,h⟩ else 0

theorem fill_measurable (D : Set ℤ) : Measurable (fillSubset n D) := by
  classical
  apply measurable_pi_lambda
  intro j
  by_cases hj : j∈D
  · have he : (fun x : D→Fin n=>fillSubset n D x j)=(fun x=>x ⟨j,hj⟩) := by funext x; simp [fillSubset,hj]
    rw [he]; exact measurable_pi_apply _
  · have he : (fun x : D→Fin n=>fillSubset n D x j)=(fun _=>0) := by funext x; simp [fillSubset,hj]
    rw [he]; exact measurable_const

theorem haar_disjoint_independent : DisjointIndependent (haarInput n) := by
  classical
  intro I J A B hIJ hA hB hDA hDB
  let f : Seq (Fin n)→+((I→Fin n)×(J→Fin n)) :=
    {toFun:=fun x=>(fun i=>x i.val,fun j=>x j.val),map_zero':=rfl,map_add':=fun _ _=>rfl}
  have hf : Measurable f := by
    change Measurable (fun x : Seq (Fin n)=>(fun i : I=>x i.val,fun j : J=>x j.val))
    exact (measurable_pi_lambda _ fun i=>measurable_pi_apply i.val).prodMk
      (measurable_pi_lambda _ fun j=>measurable_pi_apply j.val)
  have hsurj : Surjective f := by
    intro x
    let y : Seq (Fin n) := fun j=>if h : j∈I then x.1 ⟨j,h⟩ else if h : j∈J then x.2 ⟨j,h⟩ else 0
    refine ⟨y,Prod.ext ?_ ?_⟩
    · funext i
      change y i.val=x.1 i
      simp [y,i.property]
    · funext j
      change y j.val=x.2 j
      have hj : j.val∉I := fun h=>disjoint_left.mp hIJ h j.property
      simp [y,hj,j.property]
  have hp := normHaar_map _ f hf hsurj
  have he : normHaar ((I→Fin n)×(J→Fin n)) =
      (normHaar (I→Fin n)).prod (normHaar (J→Fin n)) := (normHaar_unique _ _).symm
  rw [he] at hp
  let A' : Set (I→Fin n) := fillSubset n I ⁻¹' A
  let B' : Set (J→Fin n) := fillSubset n J ⁻¹' B
  have hAm : MeasurableSet A' := fill_measurable n I hA
  have hBm : MeasurableSet B' := fill_measurable n J hB
  have ha (x : Seq (Fin n)) : (f x).1∈A' ↔ x∈A := by
    apply hDA
    intro j hj
    change fillSubset n I (fun i=>x i.val) j=x j
    simp [fillSubset,hj]
  have hb (x : Seq (Fin n)) : (f x).2∈B' ↔ x∈B := by
    apply hDB
    intro j hj
    change fillSubset n J (fun i=>x i.val) j=x j
    simp [fillSubset,hj]
  have hea : f ⁻¹' (A' ×ˢ (univ : Set (J→Fin n)))=A := by
    ext x; simp [ha x]
  have heb : f ⁻¹' ((univ : Set (I→Fin n)) ×ˢ B')=B := by
    ext x; simp [hb x]
  have heab : f ⁻¹' (A' ×ˢ B')=A∩B := by
    ext x; simp [ha x,hb x]
  change normHaar (Seq (Fin n)) (A∩B)=normHaar (Seq (Fin n)) A*normHaar (Seq (Fin n)) B
  rw [←heab,←hea,←heb,hp.measure_preimage (hAm.prod hBm).nullMeasurableSet,
    hp.measure_preimage (hAm.prod MeasurableSet.univ).nullMeasurableSet,
    hp.measure_preimage (MeasurableSet.univ.prod hBm).nullMeasurableSet,
    Measure.prod_prod,Measure.prod_prod,Measure.prod_prod]
  simp

theorem finiteIidExistence_proved : FiniteIidExistence := by
  intro n hn
  letI : NeZero n := hn
  exact ⟨haarInput n,haarInput_prob n,⟨haar_stationary n,haar_disjoint_independent n,haar_finite_marginals n⟩⟩

#print axioms finiteIidExistence_proved
end BinaryTwoBlock
