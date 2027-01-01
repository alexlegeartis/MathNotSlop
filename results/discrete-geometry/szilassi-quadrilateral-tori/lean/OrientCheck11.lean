import Data11
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orientation11 : OrientClosed tris11 := by
  intro a
  fin_cases a <;> decide


end Szilassi
