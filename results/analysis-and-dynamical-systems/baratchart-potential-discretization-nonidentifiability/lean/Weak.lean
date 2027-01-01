import AreaLaw
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
open Set Filter MeasureTheory
open scoped ENNReal Topology CompactlySupported
namespace Baratchart
noncomputable section

/-- Weak-* convergence against all continuous compactly supported test
functions, the source's topology on finite measures. For probabilities
with probability limit it is also equivalent to ordinary weak convergence. -/
def weakLimit {n : ℕ} (a : ℕ→Atom n) (l : Measure (E n)) : Prop :=
  ∀ f : E n →C_c ℝ, Tendsto (fun k : ℕ=>∫ x, f x ∂countMeasure (a k)) atTop (𝓝 (∫ x, f x ∂l))
lemma weak_unique {n : ℕ} {a : ℕ→Atom n} {l m : Measure (E n)}
    (hl : prob l) (hm : prob m) (h1 : weakLimit a l) (h2 : weakLimit a m) : l=m := by
  letI : IsFiniteMeasure l := prob_finite hl
  letI : IsFiniteMeasure m := prob_finite hm
  exact Measure.ext_of_integral_eq_on_compactlySupported (fun f=>tendsto_nhds_unique (h1 f) (h2 f))
lemma weak_const {n : ℕ} {a : ℕ→Atom n} {l : Measure (E n)}
    (h : ∀ k,countMeasure (a k)=l) : weakLimit a l := by
  intro f
  simp only [h]
  exact tendsto_const_nhds
end
end Baratchart
