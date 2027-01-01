import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Cut
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
def tail (Y : Ω → ℝ) (a : ℝ) := μ {ω | a < Y ω}
def qcut (Y : Ω → ℝ) (α : ℝ) := sInf {a | tail μ Y a ≤ ENNReal.ofReal α}
lemma qlo {Y : Ω → ℝ} {α a : ℝ} (hn : ∃ b, tail μ Y b ≤ ENNReal.ofReal α)
    (ha : ENNReal.ofReal α < tail μ Y a) : a ≤ qcut μ Y α := by
  apply le_csInf (show {b | tail μ Y b ≤ ENNReal.ofReal α}.Nonempty from hn)
  intro b hb
  by_contra! h
  exact ha.not_ge (le_trans (measure_mono (fun ω hω => lt_trans h hω)) hb)
lemma qhi {Y : Ω → ℝ} {α a : ℝ} (hp : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hs : α < 1)
    (ha : tail μ Y a ≤ ENNReal.ofReal α) : qcut μ Y α ≤ a := by
  refine csInf_le ⟨0, ?_⟩ ha
  intro b hb
  by_contra! h
  have H : tail μ Y b = 1 := by
    unfold tail
    rw [measure_congr (show {ω | b < Y ω} =ᵐ[μ] univ from by
      filter_upwards [hp] with ω hω
      exact propext (iff_of_true (lt_of_lt_of_le h hω) (mem_univ ω))),measure_univ]
  change tail μ Y b ≤ ENNReal.ofReal α at hb
  rw [H] at hb
  exact (ENNReal.ofReal_lt_one.mpr hs).not_ge hb
lemma prob_limit {A : Set Ω} {B : ℕ → Set Ω}
    (ha : MeasurableSet A) (hb : ∀ n, MeasurableSet (B n))
    (h : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᶠ n in atTop, ω ∈ B n) :
    Tendsto (fun n => μ (A ∩ B n)) atTop (𝓝 (μ A)) := by
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop ha (fun n => ha.inter (hb n))
  filter_upwards [h] with ω hw
  by_cases hx : ω ∈ A
  · filter_upwards [hw hx] with n hn
    exact ⟨fun _ => hx,fun _ => ⟨hx,hn⟩⟩
  · exact Eventually.of_forall (fun n => ⟨fun hh => hh.1,fun ha => (hx ha).elim⟩)
end
end Cut
