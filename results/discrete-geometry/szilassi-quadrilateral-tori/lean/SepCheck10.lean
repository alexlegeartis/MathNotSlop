import Data10
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem separators10 : ∀ i j:Fin 20,i≠j→
    Separates rows10 (vertices (tris10 i)) (vertices (tris10 j)) (sep10 i j) := by
  intro i
  fin_cases i <;> decide


end Szilassi
