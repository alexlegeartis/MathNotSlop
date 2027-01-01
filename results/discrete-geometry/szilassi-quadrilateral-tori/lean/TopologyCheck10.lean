import LinkCheck10
import OrientCheck10
import Checks
open Finset Set Function
namespace Szilassi
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem trianglesDistinct10 : ∀ i j:Fin 20,i≠j→vertices (tris10 i)≠vertices (tris10 j) := by
  intro i
  fin_cases i <;> decide

theorem pathCertificates10 : ∀ v:Fin 10,EdgePath tris10 (0:Fin 10) v (paths10 v) := by
  intro v
  fin_cases v <;> decide

theorem torus10 : TorusCombinatorics tris10 := by
  refine ⟨by decide,by decide,?_,by decide,?_,orientation10,?_,by decide⟩
  · intro i j h
    by_contra H
    exact trianglesDistinct10 i j H h
  · exact fun v=>⟨links10 v,linkCertificates10 v⟩
  · exact ⟨0,fun v=>⟨paths10 v,pathCertificates10 v⟩⟩

end Szilassi
