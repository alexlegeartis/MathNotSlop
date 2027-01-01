import Data11
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem linkCertificates11B : ∀ v:Fin 11,4≤v.val∧v.val<8→LinkCycle tris11 v (links11 v) := by
  intro v
  fin_cases v <;> decide
end Szilassi
