import PairSample
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
def unif : Measure ℝ := volume.restrict (Icc 0 1)
instance unifProb : IsProbabilityMeasure unif where
  measure_univ := by simp [unif, Real.volume_Icc]
instance unifNull : NullSingletonClass unif := by unfold unif; infer_instance

lemma unif_ae : ∀ᵐ u : ℝ ∂unif, u ∈ Icc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc
lemma unif_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : unif.real (Iic u) = u := by
  have E : Iic u ∩ Icc (0:ℝ) 1 = Icc 0 u := by
    ext z; simp only [mem_inter_iff,mem_Iic,mem_Icc]; constructor <;> intro H
    · exact ⟨H.2.1,H.1⟩
    · exact ⟨H.2,H.1,H.2.trans hu'⟩
  rw [Measure.real,unif,Measure.restrict_apply measurableSet_Iic,E,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hu]
lemma unif_gt {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : unif.real (Ioi u) = 1-u := by
  have E : Ioi u ∩ Icc (0:ℝ) 1 = Ioc u 1 := by
    ext z; simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]; constructor <;> intro H
    · exact ⟨H.1,H.2.2⟩
    · exact ⟨H.1,hu.trans H.1.le,H.2⟩
  rw [Measure.real,unif,Measure.restrict_apply measurableSet_Ioi,E,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hu')]
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
variable (R : α → α → Prop)
def markRel (x y : α × ℝ) : Prop := R x.1 y.1 ∧ (x.1 ≠ y.1 ∨ y.2 < x.2)
def equalityMeas := MeasurableSet {z : α × α | z.1=z.2}
lemma mark_meas (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α)) :
    MeasurableSet (relSet (markRel R)) := by
  have E : relSet (markRel R) =
      (fun z : (α×ℝ)×(α×ℝ) => (z.1.1,z.2.1)) ⁻¹' relSet R ∩
      ((fun z : (α×ℝ)×(α×ℝ) => (z.1.1,z.2.1)) ⁻¹' {z : α×α | z.1=z.2})ᶜ ∪
      ((fun z : (α×ℝ)×(α×ℝ) => (z.1.1,z.2.1)) ⁻¹' relSet R ∩
      {z : (α×ℝ)×(α×ℝ) | z.2.2 < z.1.2}) := by ext z; simp [relSet,markRel,and_or_left]
  rw [E]
  have H : Measurable (fun z : (α×ℝ)×(α×ℝ) => (z.1.1,z.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  exact ((hr.preimage H).inter (he.preimage H).compl).union
    ((hr.preimage H).inter (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_fst)))
lemma mark_asym (ha : ∀ x y, R x y → R y x → x=y) : ∀ x y, markRel R x y → ¬ markRel R y x := by
  intro x y h1 h2
  have H := ha _ _ h1.1 h2.1
  rcases h1.2 with H1|H1
  · exact H1 H
  rcases h2.2 with H2|H2
  · exact H2 H.symm
  · linarith
def markedMeasure := μ.prod unif
instance markedProb : IsProbabilityMeasure (markedMeasure μ) := by unfold markedMeasure; infer_instance
def atom (x : α) := μ.real {x}
def fail (x : α) := 1-μ.real (sect R x)
lemma atom_meas (he : equalityMeas (α:=α)) : Measurable (atom μ) := by
  have h := section_mass_real μ (fun x y : α => x=y) he
  exact h
lemma fail_meas (hr : MeasurableSet (relSet R)) : Measurable (fail μ R) :=
  measurable_const.sub (section_mass_real μ R hr)
lemma atom_nonneg (x : α) : 0 ≤ atom μ x := ENNReal.toReal_nonneg
lemma fail_nonneg (x : α) : 0 ≤ fail μ R x := sub_nonneg.mpr measureReal_le_one

lemma rectangle_real (s : Set α) (t : Set ℝ) :
    (markedMeasure μ).real (s ×ˢ t) = μ.real s * unif.real t := by
  simp [markedMeasure,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]

lemma marked_rank_formula (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α))
    (hrefl : ∀ x, R x x) (x : α) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (relRank (markedMeasure μ) (markRel R) (mark_meas R hr he)).r (x,u) =
    fail μ R x + atom μ x*u := by
  let A := sect R x \ {x}
  have hA : MeasurableSet A := (section_meas R hr x).diff (measurableSet_singleton x)
  have heq : sect (markRel R) (x,u) = (A ×ˢ univ) ∪ ({x} ×ˢ Ioi u) := by
    ext z
    constructor
    · intro hz
      rcases hz.2 with h|h
      · exact Or.inl ⟨⟨hz.1,h⟩,mem_univ _⟩
      · by_cases H : z.1=x
        · exact Or.inr ⟨H,h⟩
        · exact Or.inl ⟨⟨hz.1,H⟩,mem_univ _⟩
    · intro hz
      rcases hz with h|h
      · exact ⟨h.1.1,Or.inl h.1.2⟩
      · have hh : z.1=x := h.1
        exact ⟨by rw [hh]; exact hrefl _,Or.inr h.2⟩
  have hdis : Disjoint (A ×ˢ (univ : Set ℝ)) ({x} ×ˢ Ioi u) := by
    rw [Set.disjoint_left]
    intro z hz hz'; exact hz.1.2 hz'.1
  have ha : μ.real A + μ.real {x} = μ.real (sect R x) := by
    have H : A ∪ {x} = sect R x := by ext y; by_cases hy : y=x <;> simp [A,sect,hy,hrefl]
    rw [← H,measureReal_union]
    · exact Set.disjoint_sdiff_left
    · exact measurableSet_singleton _
  change 1-(markedMeasure μ).real (sect (markRel R) (x,u)) = _
  rw [heq,measureReal_union hdis ((measurableSet_singleton x).prod measurableSet_Ioi),
    rectangle_real,rectangle_real,probReal_univ,mul_one,unif_gt hu hu']
  dsimp [fail,atom]
  nlinarith
end
end RRRZ
#print axioms RRRZ.marked_rank_formula
