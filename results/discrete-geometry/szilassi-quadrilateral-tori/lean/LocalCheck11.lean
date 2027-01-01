import Data11
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem positive11 : ∀ v:Fin 11, 0<rows11 v 3 := by decide

theorem planes11 : ∀ i:Fin 11,FacePlane rows11 (face i) (plane11 i) := by
  intro i
  fin_cases i <;> decide

theorem isolates11 : ∀ i:Fin 22,∀ v:Fin 11,v∈vertices (tris11 i)→
    Isolates rows11 (vertices (tris11 i)) v (iso11 i v) := by
  intro i
  fin_cases i <;> decide

theorem faceIsolates11 : ∀ i:Fin 11,∀ k j:Fin 4,k≠j→
    Isolates rows11 ((face i).erase (corners i k)) (corners i j) (faceIso11 i k j) := by
  intro i
  fin_cases i <;> decide


end Szilassi
