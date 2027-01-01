import Reflection

namespace Christensen

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Kernel-checked finite Bell count, over canonical representatives (5^5
    candidate functions), not a direct computation of avoidance classes. -/
theorem bell_five : bell 5 = 52 := by
  decide

theorem example_four :
    (avoid (oneOut (top 3)) (oneOut (penult 3 (by decide))) : Finset (Part 5)).card = 35 ∧
    (avoid (oneOut (top 3)) (oneOut (second 3 (by decide))) : Finset (Part 5)).card = 34 := by
  have hh := counts (d:=3) (by decide)
  change _ = _ ∧ _ = _
  have he : bell (3+2) = 52 := bell_five
  rw [he] at hh
  exact hh

end Christensen
