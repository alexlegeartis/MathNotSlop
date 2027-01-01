import Cases
import Semantics
import FactorCount
import Reduction
import Voltage
namespace Oberwolfach

/-- The nontrivial directed equipartite uniform-cycle classification. The five
background inputs are the necessity and sufficiency reduction in the source,
the known triangle criterion, the already established prime cases, and the
classical Kirkman-frame existence theorem. No remaining cases are assumed. -/
theorem uniform_cycle_classification
    (necessity : ∀ m n t : ℕ, 1 ≤ m → 2 ≤ n → 2 ≤ t → Complete n m t → Conditions m n t)
    (sectionTen :
      (∀ t p : ℕ, t.Prime → t % 2 = 1 → p.Prime → 5 ≤ p → Complete (2*p) t t) →
      (∀ m : ℕ, m.Prime → 41 ≤ m → Complete 6 m 3) →
      ∀ m n t : ℕ, 1 ≤ m → 2 ≤ n → 2 ≤ t → Conditions m n t → Complete n m t)
    (triangles : ∀ m n : ℕ, 1 ≤ m → 3 ≤ n → 3 ∣ m*n → ¬ (m=1 ∧ n=6) → Complete n m 3)
    (known : Known) (stinson : KirkmanPrior) : Classification := by
  apply reduction necessity sectionTen triangles known
  · intro n t hn ht h5
    rcases hn with rfl|rfl|rfl
    · exact complete10 known t ht h5
    · exact complete14 known t ht h5
    · exact complete22 known t ht h5
  · exact largeCases known stinson

#print axioms uniform_cycle_classification
#print axioms affine
#print axioms inc32
#print axioms inc62
#print axioms inc64
#print axioms complete14
#print axioms frame22
#print axioms liftFrame
#print axioms assemble
#print axioms support_exact
#print axioms complete_of_design
#print axioms PentFrame.design
#print axioms VoltageLift.triangle
#print axioms VoltageLift.pentagon
end Oberwolfach
