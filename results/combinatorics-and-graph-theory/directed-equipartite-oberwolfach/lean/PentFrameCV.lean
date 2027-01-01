import PentFrameData
import Mathlib.Tactic.FinCases
import Five
open Function
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Oberwolfach.PentFrame
theorem hclosed : ∀ i:I, ∀ x:V, S i x → S i (next i x) := by intro i; fin_cases i <;> decide +kernel
theorem hvalid : ∀ i:I, ∀ x:V, S i x → E x (next i x) := by intro i; fin_cases i <;> decide +kernel
end Oberwolfach.PentFrame
