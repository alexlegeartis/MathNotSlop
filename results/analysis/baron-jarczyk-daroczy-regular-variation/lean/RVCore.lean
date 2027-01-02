import Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Filter Set Topology MeasureTheory
namespace Dar
noncomputable section
/-- Karamata's defining fixed-multiplier ratios. -/
def RV (f : ℝ→ℝ) (ρ : ℝ) : Prop := ∀ c>0,Tendsto (fun x=>f (c*x)/f x) atTop (𝓝 (c^ρ))
/-- Lebesgue measurable on the positive half-line, or having the Baire property there. -/
def Regular (f : ℝ→ℝ) : Prop :=
  (∀ U : Set ℝ, IsOpen U → NullMeasurableSet (f ⁻¹' U ∩ Ioi 0) volume) ∨
  (∀ U : Set ℝ, IsOpen U → BaireMeasurableSet (f ⁻¹' U ∩ Ioi 0))
/-- Established Bingham-Goldie-Teugels Uniform Convergence Theorem, compact positive multipliers. -/
def UniformInput : Prop := ∀ (f : ℝ→ℝ) (ρ : ℝ), Positive f → Regular f → RV f ρ →
  ∀ a b : ℝ, 0<a → a≤b → ∀ ε>0, ∀ᶠ x in atTop, ∀ u∈Icc a b, |f (u*x)/f x-u^ρ|≤ε
/-- Established Potter upper/lower consequence: specialize to y=x² and A=2, both orders. -/
def PotterInput : Prop := ∀ (f : ℝ→ℝ) (ρ : ℝ), Positive f → Regular f → RV f ρ →
  ∀ ε>0, ∀ᶠ x in atTop, (1/2:ℝ)*x^(ρ-ε)≤f (x^2)/f x ∧ f (x^2)/f x≤2*x^(ρ+ε)
end
end Dar
