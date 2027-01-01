import Base
namespace Hoehner
open scoped RealInnerProductSpace InnerProductSpace
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma pair_rot (x y u v : U E) (h : ⟪(x:E),(y:E)⟫_ℝ = ⟪(u:E),(v:E)⟫_ℝ) :
    ∃ R : Rot E, rotateUnit R x = u ∧ rotateUnit R y = v := by
  let A : Rot E := reflection (ℝ ∙ ((x:E)-(u:E)))ᗮ
  have hx : A x = u := reflection_sub (by simp)
  let B : Rot E := reflection (ℝ ∙ (A y-(v:E)))ᗮ
  have hy : B (A y) = v := reflection_sub (by simp)
  have he : ⟪(u:E),A y⟫_ℝ = ⟪(u:E),(v:E)⟫_ℝ := by
    calc
      _ = ⟪A x,A y⟫_ℝ := by rw [hx]
      _ = _ := (A.inner_map_map (x:E) (y:E)).trans h
  have hu : B u = u := by
    apply reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    first | exact (inner_sub_right ..).trans (sub_eq_zero.mpr he)
          | rw [real_inner_comm,inner_sub_right,he,sub_self]
  refine ⟨A.trans B,Subtype.ext ?_,Subtype.ext ?_⟩
  · change B (A x) = u
    rw [hx,hu]
  · exact hy
end Hoehner
