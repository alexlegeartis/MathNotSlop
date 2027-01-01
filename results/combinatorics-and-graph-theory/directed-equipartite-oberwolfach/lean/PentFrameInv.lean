import PentFrameData
import Mathlib.Tactic.FinCases
import Five
open Function
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Oberwolfach.PentFrame
theorem hinv : ∀ i:I, ∀ x:V, S i x → lookup x (next i x)=i := by intro i; fin_cases i <;> decide +kernel
end Oberwolfach.PentFrame
