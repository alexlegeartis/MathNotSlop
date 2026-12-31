import Check00
import Check01
import Check02
import Check10
import Check11
import Check12
namespace StrausWilf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Kernel-evaluated 720 bounded first-occurrence codes. Each of the 24
closed checks covers 30 words and all 16 request subsets. -/
theorem finite_check :
    ∀ a b c d e, Compatible (word a b c d e) → MotifBounds (word a b c d e) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact check000
  · exact check001
  · exact check002
  · exact check003
  · exact check010
  · exact check011
  · exact check012
  · exact check013
  · exact check020
  · exact check021
  · exact check022
  · exact check023
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check120
  · exact check121
  · exact check122
  · exact check123
theorem bounded_check (m:Fin 6→Fin 6) (hb:∀ i,m i≤i) (hc:Compatible m) :
    MotifBounds m := by
  let a:Fin 2:=⟨(m 1).val,by have h:=hb 1; omega⟩
  let b:Fin 3:=⟨(m 2).val,by have h:=hb 2; omega⟩
  let c:Fin 4:=⟨(m 3).val,by have h:=hb 3; omega⟩
  let d:Fin 5:=⟨(m 4).val,by have h:=hb 4; omega⟩
  have E:word a b c d (m 5)=m := by
    funext i
    fin_cases i
    · have h:=hb 0
      have hh:m 0=0:=le_antisymm h (Fin.zero_le _)
      simpa [word,mk6] using hh.symm
    all_goals apply Fin.ext; rfl
  have H:=finite_check a b c d (m 5)
  rw [E] at H
  exact H hc

#print axioms finite_check
#print axioms bounded_check
end StrausWilf
