import PentFrameData
import Mathlib.Tactic.FinCases
import Five
open Function
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Oberwolfach.PentFrame
theorem hperiod : ∀ i:I, ∀ x:V, S i x → (next i)^[5] x=x := by intro i; fin_cases i <;> decide +kernel
end Oberwolfach.PentFrame
