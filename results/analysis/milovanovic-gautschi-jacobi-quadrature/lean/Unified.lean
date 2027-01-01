import Sharp
namespace JacobiSharp
theorem outside (u : ℝ) (hu : u < 0 ∨ 1 < u) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ 0 < A+u ∧ 0 < B+u ∧
      0 < (A+u)*(A+u+1)/((A+B+2*u)*(A+B+2*u+1)) -
        2*(A+1)/(A+B+2)*((A+u)/(A+B+2*u)) + A*(A+1)/((A+B+1)*(A+B+2)) := by
  rcases hu with h | h
  · let a := 1-u
    have ha : 1 < a := by dsimp [a]; linarith
    have hp : 0 < a := by linarith
    have he : a+u = 1 := by dsimp [a]; ring
    refine ⟨a,a,hp,hp,by linarith,by linarith,?_⟩
    rw [he, show a+a+2*u=2 by linarith]
    have hi : 2*(a+1)/(a+a+2)=1 := by field_simp <;> ring
    rw [hi]
    have hj : a*(a+1)/((a+a+1)*(a+a+2)) = a/(2*(2*a+1)) := by
      field_simp
      <;> ring
    rw [hj]
    have hk : (1:ℝ)/6 < a/(2*(2*a+1)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  · obtain ⟨b,hb,hpos,_⟩ := upper u h
    refine ⟨1,b+1,by norm_num,by linarith,by linarith,by linarith,?_⟩
    rw [show (1:ℝ)+(b+1)+2*u=b+2*u+2 by ring,
        show (1:ℝ)+(b+1)+1=b+3 by ring,
        show (1:ℝ)+(b+1)+2=b+4 by ring,
        show (1:ℝ)+u=u+1 by ring,
        show u+1+1=u+2 by ring,
        show b+2*u+2+1=b+2*u+3 by ring]
    norm_num at hpos ⊢
    exact hpos
end JacobiSharp
