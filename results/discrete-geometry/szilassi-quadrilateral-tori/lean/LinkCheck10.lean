import Data10
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem linkCertificates10 : ∀ v:Fin 10,LinkCycle tris10 v (links10 v) := by
  intro v
  fin_cases v <;> decide


end Szilassi
