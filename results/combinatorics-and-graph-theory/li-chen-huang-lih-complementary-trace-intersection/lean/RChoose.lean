import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
open scoped BigOperators
namespace Trace
noncomputable def rchoose (x : ℝ) (r : ℕ) : ℝ := (∏ i ∈ Finset.range r, (x-(i:ℝ))) / (r.factorial:ℝ)
end Trace
