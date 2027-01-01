import Data10
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem positive10 : ∀ v:Fin 10, 0<rows10 v 3 := by decide

theorem planes10 : ∀ i:Fin 10,FacePlane rows10 (face i) (plane10 i) := by
  intro i
  fin_cases i <;> decide

theorem isolates10 : ∀ i:Fin 20,∀ v:Fin 10,v∈vertices (tris10 i)→
    Isolates rows10 (vertices (tris10 i)) v (iso10 i v) := by
  intro i
  fin_cases i <;> decide

theorem faceIsolates10 : ∀ i:Fin 10,∀ k j:Fin 4,k≠j→
    Isolates rows10 ((face i).erase (corners i k)) (corners i j) (faceIso10 i k j) := by
  intro i
  fin_cases i <;> decide


end Szilassi
