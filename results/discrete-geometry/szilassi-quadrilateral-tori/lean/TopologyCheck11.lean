import LinkCheck11
import OrientCheck11
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem trianglesDistinct11 : ∀ i j:Fin 22,i≠j→vertices (tris11 i)≠vertices (tris11 j) := by
  intro i
  fin_cases i <;> decide

theorem pathCertificates11 : ∀ v:Fin 11,EdgePath tris11 (0:Fin 11) v (paths11 v) := by
  intro v
  fin_cases v <;> decide

theorem torus11 : TorusCombinatorics tris11 := by
  refine ⟨by decide,by decide,?_,by decide,?_,orientation11,?_,by decide⟩
  · intro i j h
    by_contra H
    exact trianglesDistinct11 i j H h
  · exact fun v=>⟨links11 v,linkCertificates11 v⟩
  · exact ⟨0,fun v=>⟨paths11 v,pathCertificates11 v⟩⟩

end Szilassi
