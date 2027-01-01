import Data10
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem quads10 : QuadCombinatorics bits10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide
  · intro i
    fin_cases i <;> decide
  · decide
  · decide
  · intro v
    fin_cases v <;> decide
  · intro a
    fin_cases a <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

theorem quadStars10 : ∀ v:Fin 10,QuadStar v := by
  intro v
  fin_cases v <;> decide

end Szilassi
