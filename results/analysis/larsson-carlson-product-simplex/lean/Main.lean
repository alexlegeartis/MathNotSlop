import SourceScope
import Scalar
import General
import ExactRearrange
import ExactMultiplier
open scoped NNReal ENNReal
open MeasureTheory
namespace Carlson

/-- Remark 8, necessity; no extra mathematical premise. -/
theorem larsson_product_necessity (p:Params) (k n:ℕ) (hkn:k≤n)
    (s:Fin k→ℝ) (hs:∀ i,0≤s i) :
    UniversalAt p k n s → Region p k s := fixed_product_necessity hkn hs

/-- Remark 8, exact region in each fixed product dimension. The forward
sufficient implication is the earlier Theorem 5, not a new bridge. -/
theorem larsson_product (prior:LarssonPositive) (p:Params) (k n:ℕ) (hkn:k≤n)
    (s:Fin k→ℝ) (hs:∀ i,0≤s i) : UniversalAt p k n s ↔ Region p k s :=
  fixed_product_iff (source_sufficiency prior) p k n hkn s hs

/-- Remark 9, distinct endpoint exponents, sigma-finite measure. -/
theorem carlson_unequal (hl:HardyLittlewoodPrior) {α:Type} [MeasurableSpace α]
    (p:Params) (μ:Measure α) [SigmaFinite μ] (w:Weights α) (h:p.d0≠p.d1) :
    Holds p μ w ↔ Weak p.dq (densityMeasure p μ w) (weakB p w) :=
  unequal_fixed (rearrange_from_HL hl) p μ w h

/-- Remark 9, equal endpoint exponents, sigma-finite measure. -/
theorem carlson_equal {α:Type} [MeasurableSpace α]
    (p:Params) (μ:Measure α) [SigmaFinite μ] (w:Weights α) (h:p.d0=p.d1) :
    Holds p μ w ↔ ShellTest p μ w :=
  equal_fixed multiplier_direct p μ w h

/-- General measure, with distinct endpoint exponents: uniform local tests. -/
theorem carlson_unequal_general (hl:HardyLittlewoodPrior) {α:Type} [MeasurableSpace α]
    (p:Params) (μ:Measure α) (w:Weights α) (h:p.d0≠p.d1) :
    Holds p μ w ↔ LocalWeak p μ w :=
  unequal_general (rearrange_from_HL hl) p μ w h

/-- General measure, with two equal finite endpoints: uniform local tests. -/
theorem carlson_equal_general_finite {α:Type} [MeasurableSpace α]
    (p:Params) (μ:Measure α) (w:Weights α) (he:p.d0=p.d1) (hp:0<p.d0) :
    Holds p μ w ↔ LocalShell p μ w :=
  equal_general_finite multiplier_direct p μ w he hp

/-- General measure, both endpoints infinite: global shell test. -/
theorem carlson_equal_general_infinite {α:Type} [MeasurableSpace α]
    (p:Params) (μ:Measure α) (w:Weights α) (h0:p.d0=0) (h1:p.d1=0) :
    Holds p μ w ↔ ShellTest p μ w :=
  equal_general_infinite p μ w h0 h1

#print axioms test_iff_literal
#print axioms scalar_iff_test
#print axioms vector_of_test
#print axioms weak_zero_iff
#print axioms larsson_product_necessity
#print axioms larsson_product
#print axioms multiplier_direct
#print axioms rearr_power
#print axioms carlson_unequal
#print axioms carlson_equal
#print axioms carlson_unequal_general
#print axioms carlson_equal_general_finite
#print axioms carlson_equal_general_infinite
#check larsson_product
#check carlson_unequal
#check carlson_equal
#check carlson_unequal_general
#check carlson_equal_general_finite
#check carlson_equal_general_infinite
end Carlson
