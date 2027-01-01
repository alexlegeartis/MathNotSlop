import Sample
import CountHistory
import Canonical
import Unique
import Mathlib.MeasureTheory.Measure.MeasureSpace
open scoped ENNReal
open MeasureTheory Filter Finset
namespace EPPF
noncomputable section
open scoped Classical

def observedHistory (s : Path) {n : ℕ} (i : Fin n) : Prop :=
  ∀ j < i, sampleKey s j ≠ sampleKey s i

def HistEvent (n k : ℕ) (h : Fin n→Prop) : Set Joint :=
  {x | blocksSeen x.2 n=k ∧ ∀ i, observedHistory x.2 i ↔ h i}

theorem history_matches {n k : ℕ} {f : Fin n→Fin k} {s : Path} (h : Matches f s)
    (i : Fin n) : history f i ↔ observedHistory s i := by
  unfold history observedHistory
  constructor <;> intro H j hj he
  · exact H j hj ((h j i).mpr ((sampleKey_eq s j i).mp he))
  · exact H j hj ((sampleKey_eq s j i).mpr ((h j i).mp he))

theorem hist_union (n k : ℕ) (h : Fin n→Prop) :
    HistEvent n k h = ⋃ f ∈ words n k h, {x : Joint | Matches f x.2} := by
  ext x
  simp only [HistEvent,Set.mem_setOf_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨hb,hh⟩
    obtain ⟨j,f,hf,eq⟩ := canonical_exists (fun i : Fin n => sampleKey x.2 i)
    have hm : Matches f x.2 := fun i j=>(eq i j).trans (sampleKey_eq x.2 i j)
    have E : blocksSeen x.2 n=j := cylinder_blocks x.2 hf hm
    have H : j=k := E.symm.trans hb
    clear E
    subst j
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,hf,fun i=>(history_matches hm i).trans (hh i)⟩,hm⟩
  · rintro ⟨f,hf,hm⟩
    have H := (mem_filter.mp hf).2
    exact ⟨cylinder_blocks x.2 H.1 hm,fun i=>(history_matches hm i).symm.trans (H.2 i)⟩

theorem measurable_label (i a : ℕ) :
    MeasurableSet {x : Joint | x.2 i=some a} := by
  have E : MeasurableSet ({some a} : Set (Option ℕ)) := by
    change True
    trivial
  exact E.preimage ((measurable_pi_apply i).comp measurable_snd)

theorem measurable_rel {n : ℕ} (i j : Fin n) :
    MeasurableSet {x : Joint | i=j ∨ ∃ a : ℕ, x.2 i=some a ∧ x.2 j=some a} := by
  by_cases H : i=j
  · simp [H]
  · have E : {x : Joint | i=j ∨ ∃ a : ℕ, x.2 i=some a ∧ x.2 j=some a} =
      ⋃ a : ℕ, ({x : Joint | x.2 i=some a} ∩ {x : Joint | x.2 j=some a}) := by
      ext x
      simp [H]
    rw [E]
    exact MeasurableSet.iUnion fun a=>(measurable_label i a).inter (measurable_label j a)

theorem measurable_matches {n k : ℕ} (f : Fin n→Fin k) :
    MeasurableSet {x : Joint | Matches f x.2} := by
  have E : {x : Joint | Matches f x.2} =
    ⋂ i : Fin n, ⋂ j : Fin n, {x : Joint |
      f i=f j ↔ i=j ∨ ∃ a : ℕ, x.2 i=some a ∧ x.2 j=some a} := by
    ext x; simp [Matches]
  rw [E]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases H : f i=f j
  · simpa [H] using measurable_rel i j
  · simp only [H,false_iff]
    exact (measurable_rel i j).compl

theorem disjoint_matches {n k : ℕ} {f g : Fin n→Fin k} (hf : canonical f)
    (hg : canonical g) (hne : f≠g) :
    Disjoint {x : Joint | Matches f x.2} {x : Joint | Matches g x.2} := by
  rw [Set.disjoint_left]
  intro x H J
  exact hne (canonical_unique hf hg fun i j=>(H i j).trans (J i j).symm)

theorem measure_history {R : PaintLaw} {P : Law} (S : SampleLaw R P) (n k : ℕ)
    (h : Fin n→Prop) : S.ν (HistEvent n k h) = ENNReal.ofReal (histWeight P n k h) := by
  rw [hist_union,measure_biUnion_finset]
  · unfold histWeight
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>P.nonneg _)]
    apply sum_congr rfl
    intro f hf
    exact S.cylinder n k f (mem_filter.mp hf).2.1
  · intro f hf g hg hne
    exact disjoint_matches (mem_filter.mp hf).2.1 (mem_filter.mp hg).2.1 hne
  · intro f _
    exact measurable_matches f

theorem histWeight_nonneg (P : Law) (n k : ℕ) (h : Fin n→Prop) : 0≤histWeight P n k h :=
  sum_nonneg fun _ _=>P.nonneg _

def ActualMarkov {R : PaintLaw} {P : Law} (S : SampleLaw R P) : Prop :=
  ∃ q : ℕ→ℕ→ℝ, ∀ n k (h : Fin n→Prop),
    (S.ν (HistEvent (n+1) (k+1) (nextHistory h))).toReal =
      q n k * (S.ν (HistEvent n k h)).toReal

theorem actual_markov_iff {R : PaintLaw} {P : Law} (S : SampleLaw R P) :
    ActualMarkov S ↔ Markov P := by
  unfold ActualMarkov Markov
  simp_rw [measure_history,ENNReal.toReal_ofReal (histWeight_nonneg P _ _ _)]

theorem key_image_count (s : Path) (n : ℕ) :
    ((range n).image (sampleKey s)).card=blocksSeen s n := by
  have E : (range n).image (sampleKey s)=(atomSeen s n).disjSum (dustSeen s n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
      cases h : s i with
      | none =>
        simp only [sampleKey,h]
        exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨hi,h⟩)
      | some a =>
        simp only [sampleKey,h]
        exact inl_mem_disjSum.mpr ((atom_mem s n a).mpr ⟨i,mem_range.mp hi,h⟩)
    · intro hz
      cases z with
      | inl a =>
        obtain ⟨i,hi,he⟩ := (atom_mem s n a).mp (inl_mem_disjSum.mp hz)
        exact mem_image.mpr ⟨i,mem_range.mpr hi,by simp [sampleKey,he]⟩
      | inr i =>
        obtain ⟨hi,he⟩ := mem_filter.mp (inr_mem_disjSum.mp hz)
        exact mem_image.mpr ⟨i,hi,by simp [sampleKey,he]⟩
  rw [E,card_disjSum,blocksSeen]

theorem history_increment (s : Path) {n : ℕ} (i : Fin n) :
    observedHistory s i ↔ blocksSeen s (i.val+1)=blocksSeen s i.val+1 := by
  rw [←key_image_count,←key_image_count,range_add_one,image_insert]
  have E : sampleKey s i ∉ (range i.val).image (sampleKey s) ↔ observedHistory s i := by
    simp only [mem_image,mem_range,not_exists,not_and,observedHistory]
    exact ⟨fun h j hj e=>h j (show j.val < i.val from hj) e,
      fun h j hj e=>h ⟨j,hj.trans i.isLt⟩ (show (⟨j,hj.trans i.isLt⟩ : Fin n) < i from hj) e⟩
  rw [← E]
  by_cases H : sampleKey s i ∈ (range i.val).image (sampleKey s)
  · simp [H]
  · simp [H,card_insert_of_notMem]
end
end EPPF
