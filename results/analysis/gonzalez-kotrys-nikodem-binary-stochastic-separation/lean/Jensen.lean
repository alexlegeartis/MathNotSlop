import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Real.Basic
open MeasureTheory Finset
namespace StochJensen
variable {E Ω ι : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]
lemma finite (μ : Measure Ω) (D : Set E) (hd : Convex ℝ D) (Z : E → Ω → ℝ)
    (hc : ∀ x ∈ D, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ᵐ ω ∂μ, Z (a • x + b • y) ω ≤ a * Z x ω + b * Z y ω)
    (s : Finset ι) (w : ι → ℝ) (x : ι → E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, x i ∈ D) :
    ∀ᵐ ω ∂μ, Z (∑ i ∈ s, w i • x i) ω ≤ ∑ i ∈ s, w i * Z (x i) ω := by
  let A : Set (E × (Ω → ℝ)) := {p | p.1 ∈ D ∧ ∀ᵐ ω ∂μ, Z p.1 ω ≤ p.2 ω}
  have hA : Convex ℝ A := by
    intro p hp q hq a b ha hb hab
    refine ⟨hd hp.1 hq.1 ha hb hab, ?_⟩
    filter_upwards [hp.2, hq.2, hc p.1 hp.1 q.1 hq.1 a b ha hb hab] with ω hp' hq' H
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb))
  have h := hA.sum_mem (z := fun i => (x i, Z (x i))) hw hs
    (fun i hi => ⟨hx i hi, Filter.Eventually.of_forall fun _ => le_rfl⟩)
  simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.2
end StochJensen
