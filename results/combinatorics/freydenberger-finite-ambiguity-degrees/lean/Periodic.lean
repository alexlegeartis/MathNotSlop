import PairSplice
namespace FA
open List

theorem wordPow_succ {A : Type*} (w : List A) (i : ℕ) :
    wordPow w (i+1)=w++wordPow w i := by
  simp [wordPow,List.replicate_succ]

/-- Elementary periodic reduction: repeatedly remove a complete copy of B
from the beginning of X until its residual length is smaller than |B|. -/
theorem periodic_of_shift {A B X : Word} (hB : B≠[]) (E : X++A=B++X) :
    ∃ (i : ℕ) (z : Word), ProperOrEmpty z B ∧ X=wordPow B i++z ∧ z++A=B++z := by
  generalize hl : X.length=n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    have hX0 : X <+: B++X := by rw [←E]; exact List.prefix_append _ _
    have hB0 : B <+: X++A := by rw [E]; exact List.prefix_append _ _
    by_cases hlt : X.length<B.length
    · have hp : X <+: B :=
        List.prefix_of_prefix_length_le hX0 (List.prefix_append _ _) hlt.le
      refine ⟨0,X,?_,rfl,E⟩
      by_cases hX : X=[]
      · exact Or.inl hX
      · exact Or.inr ⟨⟨X.length,hlt⟩,List.length_pos_iff.2 hX,List.prefix_iff_eq_take.mp hp⟩
    · have hle : B.length≤X.length := by omega
      have hp : B <+: X :=
        List.prefix_of_prefix_length_le hB0 (List.prefix_append _ _) hle
      obtain ⟨Y,hY⟩ := hp
      have eY : Y++A=B++Y := by
        apply List.append_cancel_left (as:=B)
        rw [←hY] at E
        simpa only [List.append_assoc] using E
      have hYlen := congrArg List.length hY
      simp only [List.length_append] at hYlen
      have hBpos := List.length_pos_iff.2 hB
      obtain ⟨i,z,hz,hYz,ez⟩ := ih Y.length (by omega) eY rfl
      refine ⟨i+1,z,hz,?_,ez⟩
      rw [wordPow_succ,←hY,hYz]; simp only [List.append_assoc]

/-- The paper's entire ordered Claim A1 form follows from the simpler splice
lemma, with the periodic description now proved rather than assumed. -/
theorem ms_shape_proved : MSShape := by
  intro u v w M p q E hl
  obtain ⟨z,nu,mu,hxp,hxq,hyp,hLn,eX,eY⟩ := pair_form M E hl
  let D := Dword u v w
  let V := Vword u v w
  have hnD : nu++D≠[] := by simp [D,Dword,M.un]
  have hnV : nu++V≠[] := by simp [V,Vword,M.vn]
  have eX' : z++(V++mu)=(nu++D)++z := by simpa only [D,V,List.append_assoc] using eX
  have eY' : y q++(D++mu)=(nu++V)++y q := by simpa only [D,V,List.append_assoc] using eY
  obtain ⟨i,zeta,hzeta,hz,ez⟩ := periodic_of_shift hnD eX'
  obtain ⟨j,eta,heta,hy,ey⟩ := periodic_of_shift hnV eY'
  refine ⟨nu,mu,zeta,eta,i,j,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [D,Dword,List.append_assoc] using hzeta
  · simpa only [V,Vword,List.append_assoc] using heta
  · simpa only [D,V,Dword,Vword,List.append_assoc] using ez
  · simpa only [D,V,Dword,Vword,List.append_assoc] using ey
  · rw [hxp,hz]
    simp only [D,Dword,List.append_assoc]
  · rw [hyp,hy]
    simp only [V,Vword,Dword,List.append_assoc]
  · rw [hxq,hxp,hz]
    simp only [D,Dword,List.append_assoc]
  · simpa only [V,Vword,List.append_assoc] using hy

end FA
