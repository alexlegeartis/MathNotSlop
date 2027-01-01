import LinkCheck11A
import LinkCheck11B
import LinkCheck11C
namespace Szilassi
theorem linkCertificates11 (v:Fin 11) : LinkCycle tris11 v (links11 v) := by
  by_cases h:v.val<4
  · exact linkCertificates11A v h
  · by_cases h':v.val<8
    · exact linkCertificates11B v ⟨by omega,h'⟩
    · exact linkCertificates11C v (by omega)
end Szilassi
