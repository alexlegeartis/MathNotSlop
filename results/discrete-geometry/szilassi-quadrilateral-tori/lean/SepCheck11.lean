import Data11
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem separators11 : ∀ i j:Fin 22,i≠j→
    Separates rows11 (vertices (tris11 i)) (vertices (tris11 j)) (sep11 i j) := by
  intro i
  fin_cases i <;> decide


end Szilassi
