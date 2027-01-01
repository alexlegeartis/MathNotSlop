import Path
import Mathlib.Probability.Process.Filtration
open MeasureTheory
namespace Branch
variable {Ω Θ : Type*} [MeasurableSpace Θ]
def trunc (d : Θ) (n : ℕ) (H : Hist Θ) (v : List ℕ) := if v.length < n then H v else d
def history (d : Θ) (I : Ω → Hist Θ) (n : ℕ) := trunc d n ∘ I
abbrev fullSigma (I : Ω → Hist Θ) := (inferInstance : MeasurableSpace (Hist Θ)).comap I
lemma meas_trunc (d : Θ) (n : ℕ) : Measurable (trunc d n) := by
  apply measurable_pi_lambda
  intro v
  by_cases h : v.length < n
  · simpa [trunc,h] using (measurable_pi_apply v : Measurable (fun H : Hist Θ => H v))
  · simpa [trunc,h] using (measurable_const : Measurable (fun _ : Hist Θ => d))
lemma history_mono (d : Θ) (I : Ω → Hist Θ) :
    Monotone (fun n => fullSigma (history d I n)) := by
  intro n m h
  apply MeasurableSpace.comap_le_comap_of_eq_comp (trunc d n) (meas_trunc d n)
  funext w v
  by_cases hv : v.length < n
  · simp [history,trunc,hv,lt_of_lt_of_le hv h]
  · simp [history,trunc,hv]
lemma history_all (d : Θ) (I : Ω → Hist Θ) :
    (⨆ n, fullSigma (history d I n)) = fullSigma I := by
  apply le_antisymm
  · exact iSup_le fun n => MeasurableSpace.comap_le_comap_of_eq_comp
      (trunc d n) (meas_trunc d n) rfl
  change (inferInstance : MeasurableSpace (Hist Θ)).comap I ≤ _
  letI : MeasurableSpace Ω := ⨆ n, fullSigma (history d I n)
  apply Measurable.comap_le
  apply measurable_pi_lambda
  intro v
  rw [measurable_iff_comap_le]
  refine le_iSup_of_le (v.length+1) ?_
  apply MeasurableSpace.comap_le_comap_of_eq_comp (fun H : Hist Θ => H v) (measurable_pi_apply v)
  funext w
  simp [history,trunc]
def histFiltration [m : MeasurableSpace Ω] (d : Θ) (I : Ω → Hist Θ) (h : Measurable I) :
    Filtration ℕ m where
  seq n := fullSigma (history d I n)
  mono' := history_mono d I
  le' n := ((meas_trunc d n).comp h).comap_le
end Branch
