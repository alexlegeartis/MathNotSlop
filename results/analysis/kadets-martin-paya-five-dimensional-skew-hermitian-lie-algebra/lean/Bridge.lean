import Triple
import Complete
import Complement
namespace KMP
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem CompactBracket.commutingFrame (B : CompactBracket E)
    (hd : Module.finrank ℝ E = 5) :
    ∃ b : OrthonormalBasis (Fin 5) ℝ E,
      B.br (b 0) (b 3) = 0 ∧ B.br (b 0) (b 4) = 0 ∧ B.br (b 3) (b 4) = 0 := by
  by_cases h : ∃ x y, B.br x y ≠ 0
  · obtain ⟨M,x,y,z,hm,hx,hy,hz,hxy,hyz,hzx,xy,yz,zx⟩ := B.maxTriple h
    obtain ⟨b,bx,by',bz⟩ := completeThree hd hx hy hz hxy hyz hzx
    subst x; subst y; subst z
    refine ⟨b,B.complement hm xy yz zx (b.orthonormal.1 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (totalFive b)⟩
    all_goals exact b.orthonormal.2 (by decide)
  · have h0 : ∀ x y, B.br x y = 0 := fun x y => Classical.byContradiction fun hh => h ⟨x,y,hh⟩
    let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
    exact ⟨b,h0 _ _,h0 _ _,h0 _ _⟩
end KMP
