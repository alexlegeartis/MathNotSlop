import Data10
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orientation10 : OrientClosed tris10 := by
  intro a
  fin_cases a <;> decide


end Szilassi
