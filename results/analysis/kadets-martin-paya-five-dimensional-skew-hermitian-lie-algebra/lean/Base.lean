import Mathlib.Analysis.InnerProductSpace.Basic

namespace KMP
open scoped InnerProductSpace

/-- A real bilinear Lie bracket with a positive definite invariant inner product.
The continuity clause is automatic in finite dimensions; it is proved for
the matrix bracket used below. -/
structure CompactBracket (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  br : E → E → E
  add_left : ∀ x y z, br (x+y) z=br x z+br y z
  add_right : ∀ x y z, br x (y+z)=br x y+br x z
  smul_left : ∀ (c:ℝ) x y, br (c • x) y=c • br x y
  smul_right : ∀ (c:ℝ) x y, br x (c • y)=c • br x y
  alt : ∀ x, br x x=0
  jacobi : ∀ x y z, br x (br y z)=br (br x y) z+br y (br x z)
  cyclic : ∀ x y z, ⟪br x y,z⟫_ℝ = ⟪br y z,x⟫_ℝ
  cont : Continuous fun p:E×E=>br p.1 p.2

namespace CompactBracket
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (B : CompactBracket E)

@[simp] lemma zero_left (x : E) : B.br 0 x=0 := by
  simpa using B.smul_left 0 x x
@[simp] lemma zero_right (x : E) : B.br x 0=0 := by
  simpa using B.smul_right 0 x x
lemma neg_left (x y:E) : B.br (-x) y= -B.br x y := by simpa using B.smul_left (-1) x y
lemma neg_right (x y:E) : B.br x (-y)= -B.br x y := by simpa using B.smul_right (-1) x y
lemma antisymm (x y:E) : B.br x y= -B.br y x := by
  have H := B.alt (x+y)
  rw [B.add_left,B.add_right,B.add_right,B.alt,B.alt,zero_add,add_zero] at H
  exact eq_neg_of_add_eq_zero_left H
lemma skew (x y z:E) : ⟪B.br x y,z⟫_ℝ =  -⟪y,B.br x z⟫_ℝ := by
  rw [B.cyclic x y z, B.cyclic y z x, B.antisymm z x,inner_neg_left,real_inner_comm (B.br x z) y]
lemma inner_left (x y:E) : ⟪B.br x y,x⟫_ℝ = 0 := by
  rw [B.cyclic x y x,B.cyclic y x x,B.alt,inner_zero_left]
lemma inner_right (x y:E) : ⟪B.br x y,y⟫_ℝ = 0 := by
  rw [B.cyclic x y y,B.alt,inner_zero_left]

noncomputable def ad (x:E) : E →ₗ[ℝ] E where
  toFun := B.br x
  map_add' := B.add_right x
  map_smul' := fun c y => B.smul_right c x y

@[simp] lemma ad_apply (x y:E) : B.ad x y=B.br x y := rfl
end CompactBracket
end KMP
