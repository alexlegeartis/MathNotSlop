import Dilog
open Real
namespace Strauch
lemma prim_endpoints (D : ℝ → ℝ) (h0 : D 0 = 0) (h1 : D 1 = -π^2/12) :
    1 + (prim2 D 0 1 - prim2 D 0 0) = 7/4-π^2/12 ∧
    1 + (prim2 D 1 1 - prim2 D 1 1) = 1 := by
  constructor
  · rw [eval2 D 0 h1, h0, Real.log_zero]
    ring
  · simp
end Strauch
