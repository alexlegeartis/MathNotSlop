import PentFrameData
import Mathlib.Tactic.FinCases
import Five
open Function
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Oberwolfach.PentFrame
theorem hhitR : ∀ x y:V, x.val ≥ 53 → E x y → S (lookup x y) x ∧ next (lookup x y) x=y := by intro i; fin_cases i <;> decide +kernel
end Oberwolfach.PentFrame
