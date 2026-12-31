import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace RRRZ
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (μ : Measure α) [IsProbabilityMeasure μ]
def iid (n : ℕ) : Measure (Fin n → α) := Measure.pi (fun _ => μ)
instance iidProb (n : ℕ) : IsProbabilityMeasure (iid μ n) := by unfold iid; infer_instance

variable (R : α → α → Prop)
def relSet := {z : α × α | R z.1 z.2}
def sect (x : α) := {y : α | R y x}
def tag (n : ℕ) (i : Fin n) : Set (Fin n → α) :=
  {z | ∀ j : Fin n, j ≠ i → R (z j) (z i)}
def win (n : ℕ) : Set (Fin n → α) := ⋃ i, tag R n i

lemma section_meas (h : MeasurableSet (relSet R)) (x : α) :
    MeasurableSet (sect R x) := h.preimage (measurable_id.prodMk measurable_const)
lemma tag_meas (h : MeasurableSet (relSet R)) (n : ℕ) (i : Fin n) :
    MeasurableSet (tag R n i) := by
  classical
  have E : tag R n i = ⋂ j : Fin n, if j ≠ i then {z | R (z j) (z i)} else univ := by
    ext z; simp only [tag,mem_setOf_eq,mem_iInter]
    constructor
    · intro hz j; split_ifs with hj
      · exact hz j hj
      · exact mem_univ _
    · intro hz j hj
      simpa [hj] using hz j
  rw [E]
  apply MeasurableSet.iInter
  intro j; split_ifs
  · exact h.preimage (show Measurable (fun z : Fin n → α => (z j,z i)) from (measurable_pi_apply j).prodMk (measurable_pi_apply i))
  · exact MeasurableSet.univ
lemma win_meas (h : MeasurableSet (relSet R)) (n : ℕ) : MeasurableSet (win R n) :=
  MeasurableSet.iUnion (tag_meas R h n)
lemma tag_pairwise (hasym : ∀ x y, R x y → ¬ R y x) (n : ℕ) :
    Pairwise (Disjoint on tag R n) := by
  intro i j hij
  change Disjoint (tag R n i) (tag R n j)
  rw [Set.disjoint_left]
  intro z hi hj
  exact hasym (z j) (z i) (hi j hij.symm) (hj i hij)

lemma tag_section (h : MeasurableSet (relSet R)) (n : ℕ) (i : Fin (n+1)) :
    iid μ (n+1) (tag R (n+1) i) = ∫⁻ x, (μ (sect R x))^n ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) i
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  let B : Set (α × (Fin n → α)) := {z | ∀ j : Fin n, R (z.2 j) z.1}
  have hB : MeasurableSet B := by
    have H : B = ⋂ j : Fin n, {z | R (z.2 j) z.1} := by ext z; simp [B]
    rw [H]
    exact MeasurableSet.iInter (fun j => h.preimage (show Measurable (fun z : α × (Fin n → α) => (z.2 j,z.1)) from ((measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst))
  have HE : e ⁻¹' B = tag R (n+1) i := by
    ext z
    change (∀ j : Fin n, R (z (i.succAbove j)) (z i)) ↔ ∀ j : Fin (n+1), j ≠ i → R (z j) (z i)
    constructor
    · intro Hz j hj
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      exact Hz k
    · intro Hz j
      exact Hz _ (Fin.succAbove_ne _ _)
  have H := hp.measure_preimage hB.nullMeasurableSet
  change iid μ (n+1) (e ⁻¹' B) = (μ.prod (iid μ n)) B at H
  rw [HE, Measure.prod_apply hB] at H
  rw [H]
  apply lintegral_congr
  intro x
  have HS : Prod.mk x ⁻¹' B = Set.pi univ (fun _ : Fin n => sect R x) := by
    ext z; simp [B,sect]
  rw [HS,iid,Measure.pi_pi _ _]
  simp

lemma section_mass_meas (h : MeasurableSet (relSet R)) :
    Measurable (fun x => μ (sect R x)) := by
  exact measurable_measure_prodMk_right h
lemma section_mass_real (h : MeasurableSet (relSet R)) :
    Measurable (fun x => μ.real (sect R x)) := (section_mass_meas μ R h).ennreal_toReal
lemma tag_real (h : MeasurableSet (relSet R)) (n : ℕ) (i : Fin (n+1)) :
    (iid μ (n+1)).real (tag R (n+1) i) = ∫ x, (μ.real (sect R x))^n ∂μ := by
  unfold Measure.real
  rw [tag_section μ R h n i, ← integral_toReal ((section_mass_meas μ R h).pow_const n).aemeasurable]
  · simp [ENNReal.toReal_pow]
  · exact Filter.Eventually.of_forall (fun x => ENNReal.pow_lt_top (measure_lt_top μ _))
lemma win_real (h : MeasurableSet (relSet R)) (hasym : ∀ x y, R x y → ¬ R y x) (n : ℕ) :
    (iid μ (n+1)).real (win R (n+1)) = ((n+1:ℕ):ℝ) * ∫ x, (μ.real (sect R x))^n ∂μ := by
  unfold win
  rw [measureReal_iUnion_fintype (tag_pairwise R hasym _) (tag_meas R h _)]
  simp_rw [tag_real μ R h n]
  simp
end
end RRRZ
#print axioms RRRZ.win_real
