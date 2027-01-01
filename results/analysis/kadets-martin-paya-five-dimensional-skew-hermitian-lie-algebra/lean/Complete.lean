import Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
open scoped InnerProductSpace
namespace KMP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem completeThree (hd : Module.finrank ℝ E = 5) {x y z : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (xy : ⟪x,y⟫_ℝ = 0) (yz : ⟪y,z⟫_ℝ = 0) (zx : ⟪z,x⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin 5) ℝ E, b 0 = x ∧ b 1 = y ∧ b 2 = z := by
  let f : Fin 5 → E := ![x,y,z,0,0]
  let s : Set (Fin 5) := {0,1,2}
  have o : Orthonormal ℝ (s.domRestrict f) := by
    constructor
    · rintro ⟨i,hi⟩
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      change ‖f i‖ = 1; rcases hi with rfl|rfl|rfl <;> simp [f,hx,hy,hz]
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ hn
      have yx := (real_inner_comm x y).trans xy
      have zy := (real_inner_comm y z).trans yz
      have xz := (real_inner_comm z x).trans zx
      change ⟪f i,f j⟫_ℝ = 0
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
        first | exact (hn rfl).elim | simp [f,xy,yx,yz,zy,zx,xz]
  obtain ⟨b,h⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by simp [hd])
  exact ⟨b,h 0 (by simp [s]),h 1 (by simp [s]),h 2 (by simp [s])⟩

theorem totalFive (b : OrthonormalBasis (Fin 5) ℝ E) (w : E)
    (h0 : ⟪w,b 0⟫_ℝ = 0) (h1 : ⟪w,b 1⟫_ℝ = 0) (h2 : ⟪w,b 2⟫_ℝ = 0)
    (h3 : ⟪w,b 3⟫_ℝ = 0) (h4 : ⟪w,b 4⟫_ℝ = 0) : w = 0 := by
  apply b.repr.injective
  rw [map_zero]
  ext i
  rw [b.repr_apply_apply,real_inner_comm]
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
end KMP
