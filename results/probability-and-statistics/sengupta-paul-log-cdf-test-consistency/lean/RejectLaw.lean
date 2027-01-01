import TestLaw
open MeasureTheory
namespace SP
noncomputable section
def rejection (P : Measure ℝ) (w : ℕ→ℕ→ℝ) (c : ℕ→ℝ) (n : ℕ) :=
  Cut.tail (orderLaw P n) (sampleTest n (w n)) (c n)

end
end SP
