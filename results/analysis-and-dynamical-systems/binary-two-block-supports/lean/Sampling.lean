import Realizations
import Mathlib.MeasureTheory.Constructions.Pi

open Set Function MeasureTheory
open scoped BigOperators ENNReal
namespace BinaryTwoBlock
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

noncomputable def iid (I : Type*) [Fintype I] : Measure (I→X) := Measure.pi fun _ : I=>μ
instance iidProb (I : Type*) [Fintype I] : IsProbabilityMeasure (iid μ I) := by
  unfold iid
  infer_instance

theorem iid_projection {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) :
    MeasurePreserving (fun x : J→X=>x ∘ e) (iid μ J) (iid μ I) := by
  classical
  have hm : Measurable (fun x : J→X=>x ∘ e) := measurable_pi_lambda _ (fun i=>measurable_pi_apply (e i))
  refine ⟨hm,?_⟩
  apply Eq.symm
  unfold iid
  apply Measure.pi_eq
  intro s hs
  let t : J→Set X := fun j=>if h : ∃ i,e i=j then s (Classical.choose h) else univ
  have ht (i : I) : t (e i)=s i := by
    have hex : ∃ k,e k=e i := ⟨i,rfl⟩
    unfold t
    rw [dif_pos hex]
    exact congrArg s (e.injective (Classical.choose_spec hex))
  have he : (fun x : J→X=>x ∘ e) ⁻¹' Set.pi univ s = Set.pi univ t := by
    ext x
    simp only [mem_preimage,mem_univ_pi,Function.comp_apply]
    constructor
    · intro h j
      by_cases hj : ∃ i,e i=j
      · obtain ⟨i,rfl⟩ := hj
        rw [ht]
        exact h i
      · simp [t,hj]
    · intro h i
      simpa only [ht] using h (e i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.pi_pi]
  -- Use the image of the injective projection, whose omitted factors are one.
  calc
    ∏ j : J,μ (t j) = ∏ j ∈ Finset.univ.map e,μ (t j) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      have hh : ¬∃ i,e i=j := by
        rintro ⟨i,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      simp [t,hh]
    _ = ∏ i : I, μ (s i) := by rw [Finset.prod_map]; simp_rw [ht]

-- Finite tuples read precisely the prescribed adjacent letters.
def TupleOK {α : Type*} (G : Graph α) (w : Word) (x : Fin (w.length+1)→α) : Prop :=
  ∀ i : Fin w.length,G (x i.castSucc) (x i.succ)=w.get i

theorem walk_tuple {α : Type*} (G : Graph α) (w : Word) (x y : α) :
    Walk G univ w x y ↔ ∃ z : Fin (w.length+1)→α,TupleOK G w z ∧ z 0=x ∧ z (Fin.last w.length)=y := by
  induction w generalizing x y with
  | nil=>
    constructor
    · rintro ⟨rfl,_⟩
      exact ⟨fun _=>x,fun i=>Fin.elim0 i,rfl,rfl⟩
    · rintro ⟨z,_,hz,hy⟩
      exact ⟨hz.symm.trans hy,mem_univ _⟩
  | cons b w ih=>
    constructor
    · rintro ⟨_,u,hxu,huy⟩
      obtain ⟨z,hz,h0,hl⟩ := (ih u y).mp huy
      refine ⟨Fin.cons x z,?_,rfl,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · simpa [TupleOK,h0] using hxu
        · simpa using hz j
      · simpa using hl
    · rintro ⟨z,hz,h0,hl⟩
      let z' : Fin (w.length+1)→α := fun i=>z i.succ
      refine ⟨mem_univ _,z' 0,?_,(ih _ _).mpr ⟨z',?_,rfl,?_⟩⟩
      · rw [←h0]
        exact hz 0
      · intro i
        exact hz i.succ
      · exact hl

theorem readable_tuple {α : Type*} (G : Graph α) (w : Word) :
    Readable G w ↔ ∃ z : Fin (w.length+1)→α,TupleOK G w z := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨z,hz,_,_⟩ := (walk_tuple G w x y).mp h
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z 0,z (Fin.last w.length),(walk_tuple _ _ _ _).mpr ⟨z,hz,rfl,rfl⟩⟩

def wordEvent (G : Graph X) (w : Word) : Set (Fin (w.length+1)→X) := {x | TupleOK G w x}

theorem measurable_wordEvent (G : Graph X) (hG : Measurable (fun z : X×X=>G z.1 z.2)) (w : Word) :
    MeasurableSet (wordEvent G w) := by
  classical
  have h : wordEvent G w = ⋂ i : Fin w.length, {x | G (x i.castSucc) (x i.succ)=w.get i} := by
    ext x; simp [wordEvent,TupleOK]
  rw [h]
  apply MeasurableSet.iInter
  intro i
  have hm : Measurable (fun x : Fin (w.length+1)→X=>(x i.castSucc,x i.succ)) :=
    (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
  exact (hG.comp hm) (measurableSet_singleton _)

noncomputable def blockProb (G : Graph X) (w : Word) : ℝ≥0∞ :=
  iid μ (Fin (w.length+1)) (wordEvent G w)

def BlockOccurs (G : Graph X) (w : Word) : Prop := 0 < blockProb μ G w

theorem empty_block_occurs (G : Graph X) : BlockOccurs μ G [] := by
  have he : wordEvent G []=univ := by ext x; simp [wordEvent,TupleOK]
  simp [BlockOccurs,blockProb,he]

theorem iid_forbidden_embedding_ae {J : Type*} [Fintype J] (G : Graph X)
    (hG : Measurable (fun z : X×X=>G z.1 z.2)) {w : Word} (hw : ¬BlockOccurs μ G w)
    (e : Fin (w.length+1) ↪ J) :
    ∀ᵐ x ∂iid μ J, ¬TupleOK G w (x ∘ e) := by
  have hz : iid μ (Fin (w.length+1)) (wordEvent G w)=0 := le_antisymm (le_of_not_gt hw) bot_le
  have he := (iid_projection μ e).measure_preimage (measurable_wordEvent G hG w).nullMeasurableSet
  rw [hz] at he
  exact ae_iff.mpr (by simpa [wordEvent] using he)

-- Every tuple has positive measure for a truly uniform law on a finite alphabet.
theorem finite_occurrence_equiv {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν]
    (hν : ∀ x,0<ν {x}) (G : Graph α) (w : Word) :
    BlockOccurs ν G w ↔ Readable G w := by
  constructor
  · intro h
    rw [readable_tuple]
    by_contra! h'
    have hz : wordEvent G w=∅ := by ext x; simp [wordEvent,h' x]
    simp [BlockOccurs,blockProb,hz] at h
  · intro h
    obtain ⟨x,hx⟩ := (readable_tuple G w).mp h
    have he : ({x} : Set (Fin (w.length+1)→α)) = Set.pi univ (fun i=>{x i}) := by
      ext y
      simp only [mem_singleton_iff,mem_univ_pi]
      exact funext_iff
    have hpos : 0 < iid ν (Fin (w.length+1)) {x} := by
      rw [he,iid,Measure.pi_pi]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _=>ne_of_gt (hν _))
    exact hpos.trans_le (measure_mono (by intro y hy; have : y=x := hy; subst y; exact hx))

#print axioms iid_projection
#print axioms finite_occurrence_equiv
end BinaryTwoBlock
