import Core
namespace Oberwolfach
def oneHole {A W F J K : Type} [Subsingleton W] [IsEmpty K] {t : ℕ}
    (H : Design ((A ⊕ W) × F) (J ⊕ K) t equip full) :
    Design ((A ⊕ W) × F) (J ⊕ K) t missing inclSupport := by
  refine Oberwolfach.convert H ?_ ?_
  · rintro ⟨a|a,x⟩ ⟨b|b,y⟩
    · simp [equip,missing]
    · simp [equip,missing]
    · simp [equip,missing]
    · have h : a=b := Subsingleton.elim _ _
      simp [equip,missing,h]
  · rintro (j|k) x
    · exact Iff.rfl
    · exact isEmptyElim k
end Oberwolfach
