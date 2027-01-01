import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Ring
open MeasureTheory
open scoped ENNReal
namespace CompactChain
noncomputable section
variable {S : Type} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

def atoms (w : S → ℝ≥0∞) : Measure S :=
  Measure.sum (fun s => w s • Measure.dirac s)

lemma atom (w : S → ℝ≥0∞) (s : S) : atoms w {s} = w s :=
  Measure.sum_smul_dirac_singleton

def transK (w : S → ℝ≥0∞) (p : S → S → ℝ≥0∞) : S → Measure S :=
  (fun s => atoms (fun t => w t * p s t))

lemma trans_atom (w : S → ℝ≥0∞) (p : S → S → ℝ≥0∞) (s t : S) :
    transK w p s {t} = w t * p s t := atom (fun y => w y * p s y) t

theorem realize (w : S → ℝ≥0∞) (p : S → S → ℝ≥0∞)
    (hw : HasSum w 1)
    (row : ∀ s, HasSum (fun t => w t * p s t) 1)
    (col : ∀ t, HasSum (fun s => w s * p s t) 1)
    (pair : ∀ s t, HasSum (fun z => w z * p s z * p z t) 1) :
    IsProbabilityMeasure (atoms w) ∧ Measurable (transK w p) ∧ (∀ s, IsProbabilityMeasure (transK w p s)) ∧
    (atoms w).bind (transK w p) = atoms w ∧
    ∀ s, (transK w p s).bind (transK w p) = atoms w := by
  have hm : Measurable (transK w p) := measurable_of_countable _
  refine ⟨hw.isProbabilityMeasure_sum_dirac_ennreal (d := id),hm,fun s =>
    (row s).isProbabilityMeasure_sum_dirac_ennreal (d := id),?_,?_⟩
  · apply Measure.ext_of_singleton
    intro t
    rw [Measure.bind_apply (measurableSet_singleton t) hm.aemeasurable,
      lintegral_countable',atom]
    calc
      _ = ∑' s, w t * (w s * p s t) := by
        apply tsum_congr
        intro s
        rw [trans_atom,atom]; ac_rfl
      _ = w t := by rw [ENNReal.tsum_mul_left,(col t).tsum_eq,mul_one]
  · intro s
    apply Measure.ext_of_singleton
    intro t
    rw [Measure.bind_apply (measurableSet_singleton t) hm.aemeasurable,lintegral_countable',atom]
    calc
      _ = ∑' z, w t * (w z * p s z * p z t) := by
        apply tsum_congr
        intro z
        rw [trans_atom,trans_atom]; ac_rfl
      _ = w t := by rw [ENNReal.tsum_mul_left,(pair s t).tsum_eq,mul_one]
end
end CompactChain
