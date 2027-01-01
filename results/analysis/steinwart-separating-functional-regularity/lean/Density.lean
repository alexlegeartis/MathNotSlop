import Kernel
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Operator.LinearIsometry

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section

variable {α : Type*} [MeasurableSpace α] (ν : Measure α)
variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Classical Lᵖ–Lᵠ duality for conjugate exponents on a finite measure space.
    The input is the actual isometric linear integral representation, not a continuity claim. -/
structure Duality where
  iso : Lp ℝ q ν ≃ₗᵢ[ℝ] (Lp ℝ p ν →L[ℝ] ℝ)
  eval : ∀ (z : Lp ℝ q ν) (f : Lp ℝ p ν),
    iso z f = ∫ x, z x * f x ∂ν

/-- All bounded probability densities, viewed as Lᵖ equivalence classes. -/
def Densities : Set (Lp ℝ p ν) :=
  {f | (∀ᵐ x ∂ν, 0 ≤ f x) ∧ (∫ x, f x ∂ν) = 1 ∧ MemLp f ∞ ν}

variable [IsProbabilityMeasure ν]

theorem dens_integrable (f : Lp ℝ p ν) : Integrable f ν := by
  apply (Lp.memLp f).integrable
  exact Fact.out

theorem dens_convex : Convex ℝ (Densities ν p) := by
  intro f hf g hg a b ha hb hab
  have hf' := dens_integrable ν p f
  have hg' := dens_integrable ν p g
  rcases hf with ⟨hf0,hf1,hfb⟩
  rcases hg with ⟨hg0,hg1,hgb⟩
  have hcoe : ⇑(a • f + b • g) =ᵐ[ν] fun x => a * f x + b * g x := by
    filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]; rfl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hcoe, hf0, hg0] with x hx hfx hgx
    rw [hx]
    positivity
  · rw [integral_congr_ae hcoe, integral_add (hf'.const_mul a) (hg'.const_mul b),
      integral_const_mul, integral_const_mul, hf1, hg1]
    linarith
  · have h := (hfb.const_mul a).add (hgb.const_mul b)
    exact (memLp_congr_ae hcoe).2 h

def densIndicator (s : Set α) (hs : MeasurableSet s) :
    Lp ℝ p ν := indicatorConstLp p hs (measure_ne_top ν s) (ν.real s)⁻¹

theorem densIndicator_ae (s : Set α) (hs : MeasurableSet s) :
    ⇑(densIndicator ν p s hs) =ᵐ[ν] s.indicator (fun _ => (ν.real s)⁻¹) :=
  indicatorConstLp_coeFn

theorem densIndicator_mem (s : Set α) (hs : MeasurableSet s) (hν : ν s ≠ 0) :
    densIndicator ν p s hs ∈ Densities ν p := by
  have hreal : 0 < ν.real s := ENNReal.toReal_pos hν (measure_ne_top ν s)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [densIndicator_ae ν p s hs] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => inv_nonneg.mpr hreal.le) _
  · rw [integral_congr_ae (densIndicator_ae ν p s hs), integral_indicator_const _ hs, smul_eq_mul]
    exact mul_inv_cancel₀ hreal.ne'
  · apply (memLp_congr_ae (densIndicator_ae ν p s hs)).2
    exact memLp_indicator_const _ hs _ (Or.inr (measure_ne_top ν s))

end
end Steinwart
