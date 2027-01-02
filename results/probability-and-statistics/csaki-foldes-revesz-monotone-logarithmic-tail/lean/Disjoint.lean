import Law
open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal
noncomputable section
namespace CFR
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X:ℕ→Ω→ℝ)
def σ (i:ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (X i) inferInstance
def part (A:Set ℕ) : MeasurableSpace Ω := ⨆ i∈A,σ X i
lemma part_le (hm:∀ i,Measurable (X i)) (A:Set ℕ) :
    part X A ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup₂_le fun i _=> (hm i).comap_le
lemma part_sum_meas (A : Finset ℕ) :
    Measurable[part X (A:Set ℕ)] (fun ω : Ω => ∑ i∈A,X i ω) := by
  refine Finset.measurable_fun_sum _ (fun j hj => measurable_iff_comap_le.mpr ?_)
  exact le_iSup₂_of_le j hj le_rfl
lemma disjoint_events {ι:Type*} [Countable ι] (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (A:ι→Set ℕ) (hd:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (E:ι→Set Ω) (hE:∀ i,MeasurableSet[part X (A i)] (E i)) : iIndepSet E μ := by
  classical
  have H : iIndep (σ X) μ := hi.iIndep
  have le (i:ℕ) : σ X i ≤ (inferInstance:MeasurableSpace Ω) := (hm i).comap_le
  refine (iIndepSet_iff _ _).mpr ?_
  intro s f hf
  have localM (i) (hsi : i∈s) : MeasurableSet[part X (A i)] (f i) := by
    have g : generateFrom {E i} ≤ part X (A i) := generateFrom_le (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hE i)
    exact g _ (hf i hsi)
  clear hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let U := ⋃ i∈s,A i
    have dis : Disjoint (A a) U := by
      apply Set.disjoint_left.mpr
      intro x hx hu
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hu
      exact Set.disjoint_left.mp (hd (show a≠j by rintro rfl; contradiction)) hx hxj
    have t := indep_iSup_of_disjoint le H dis
    have m : MeasurableSet[part X U] (⋂ j∈s,f j) := by
      apply MeasurableSet.iInter
      intro j
      apply MeasurableSet.iInter
      intro hj
      have inc : part X (A j) ≤ part X U := iSup₂_le fun i he =>
        le_iSup₂_of_le i (show i∈U from mem_iUnion₂.mpr ⟨j,hj,he⟩) le_rfl
      exact inc _ (localM j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biInter_insert,Finset.prod_insert ha,
      (Indep_iff _ _ _).mp t _ _ (localM a (Finset.mem_insert_self ..)) m,
      ih (fun j hj => localM j (Finset.mem_insert_of_mem hj))]
lemma sum_event {ι:Type*} [Countable ι] (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (A:ι→Finset ℕ) (hd:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (E:ι→Set ℝ) (hE:∀ i,MeasurableSet (E i)) :
    iIndepSet (fun i=>{ω:Ω | (∑ j∈A i,X j ω)∈E i}) μ := by
  apply disjoint_events X hm hi (fun i=>(A i:Set ℕ))
    (fun i j h=>Finset.disjoint_coe.mpr (hd h))
  intro i
  exact part_sum_meas X (A i) (hE i)
end CFR
