import Constants
import ActualD

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

/-- The original cube volume of pairwise scalar products, Strauch 2003
    pp. 468–469 and Strauch 2013 §1.24 p.161. -/
def rawCube (s : ℕ) (x : ℝ) : Set ((Fin s→ℝ) × (Fin s→ℝ)) :=
  {z | (∀ i, z.1 i ∈ Icc 0 1) ∧ (∀ i, z.2 i ∈ Icc 0 1) ∧
    (∑ i, z.1 i * z.2 i) < x}
def rawG (s : ℕ) (x : ℝ) : ℝ := (volume (rawCube s x)).toReal
def sourceDensity (s : ℕ) (x : ℝ) : ℝ :=
  ∫ z in cubeCut s x, ∏ i, -Real.log (z i)

/-- The density reduction stated and established by Strauch in his original
    2003 paper, §2 p.469, and repeated in 2013 §1.24 p.161. This is prior,
    not an assumption of any new formula. The upper endpoint 1 can be included
    in the density domain since log 1=0. -/
def SourceReduction : Prop :=
  ∀ s : ℕ, 0 < s → ∀ x ∈ Icc (0:ℝ) s, rawG s x = sourceDensity s x

theorem density_source_eq (s : ℕ) (x : ℝ) : g s x = sourceDensity s x := by
  rw [sourceDensity,← integral_indicator (cubeCut_meas s x),g]
  apply integral_congr_ae
  filter_upwards with z
  change (if total s z < x then prodPdf s z else 0) =
    (cubeCut s x).indicator (fun z => ∏ i, -Real.log (z i)) z
  by_cases hx : total s z < x
  · by_cases hc : ∀ i, z i ∈ Ioc (0:ℝ) 1
    · rw [if_pos hx,indicator_of_mem (show z ∈ cubeCut s x from ⟨hc,hx⟩)]
      unfold prodPdf
      apply Finset.prod_congr rfl
      intro i _
      simp [pdf,hc i]
    · rw [if_pos hx,indicator_of_notMem (fun hz => hc hz.1)]
      push Not at hc
      obtain ⟨i,hi⟩ := hc
      unfold prodPdf
      exact Finset.prod_eq_zero (Finset.mem_univ i) (pdf_zero_outside _ hi)
  · rw [if_neg hx,indicator_of_notMem (fun hz => hx hz.2)]

theorem raw_eq_g (R : SourceReduction) (s : ℕ) (hs : 0 < s) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) s) : rawG s x = g s x := by
  rw [R s hs x hx,← density_source_eq]

end
end Strauch
