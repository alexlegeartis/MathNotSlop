import CircleWitness
import LineWitness
import Sufficiency
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
namespace HardyPower
open Filter Topology MeasureTheory Set Real
open scoped ENNReal
noncomputable section

/-- Exact source fundamental interval [0,2π), equal to the Ioc interval
used for the integral evaluation. -/
theorem circle_measure_eq : μcircle =
    ENNReal.ofReal ((2*π)⁻¹) • volume.restrict (Ico 0 (2*π)) := by
  unfold μcircle
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ:=volume) (a:=(0:ℝ)) (b:=2*π)).symm]

/-- Every positive exponent satisfies the analytic circle Hardy inequality
exactly when it is at least one. -/
theorem circle_threshold (H:CircleHardyInput) {a:ℝ} (ha:0<a) :
    CircleBound a ↔ 1≤a := by
  refine ⟨?_,circle_sufficient H⟩
  intro B
  by_contra! hlt
  obtain ⟨f,hf,hd⟩:=circle_witness
  obtain ⟨C,hC,h⟩:=B
  have E:=h f hf
  rw [hd a ha hlt] at E
  exact ENNReal.ofReal_ne_top (top_le_iff.mp E)

/-- Every positive exponent satisfies the analytic real-line Hardy inequality
exactly when it is at least one, in Sababheh's Fourier convention. -/
theorem line_threshold (Inv:InversionInput) (H:LineHardyInput) {a:ℝ} (ha:0<a) :
    LineBound a ↔ 1≤a := by
  refine ⟨?_,line_sufficient H⟩
  intro B
  by_contra! hlt
  obtain ⟨f,hf,hd⟩:=line_witness Inv
  obtain ⟨C,hC,h⟩:=B
  have E:=h f hf
  rw [hd a ha hlt] at E
  exact ENNReal.ofReal_ne_top (top_le_iff.mp E)

/-- Both simultaneous counterexamples: no dependence on the choice
of any subunit α, and negative frequencies vanish for every witness. -/
theorem simultaneous_witnesses (Inv:InversionInput) :
    ∃ f g:ℝ→ℂ, Hcircle f ∧ Hline g ∧
      ∀ a:ℝ,0<a → a<1 → cPower a f=∞ ∧ lPower a g=∞ := by
  obtain ⟨f,hf,hdf⟩:=circle_witness
  obtain ⟨g,hg,hdg⟩:=line_witness Inv
  exact ⟨f,g,hf,hg,fun a ha ha1=>⟨hdf a ha ha1,hdg a ha ha1⟩⟩
end
end HardyPower

#print axioms HardyPower.circle_measure_eq
#print axioms HardyPower.circle_threshold
#print axioms HardyPower.line_threshold
#print axioms HardyPower.simultaneous_witnesses
#print axioms HardyPower.circle_witness
#print axioms HardyPower.line_witness
#print axioms HardyPower.ck_fourier
#print axioms HardyPower.ck_norm
#print axioms HardyPower.G_transform
#print axioms HardyPower.G_L1
#print axioms HardyPower.mix_FT_hasSum
#print axioms HardySupport.weights
