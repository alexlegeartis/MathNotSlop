import Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
open scoped InnerProductSpace
namespace Larman
noncomputable section
abbrev E4 := EuclideanSpace ℝ (Fin 4)
def coords (x : V) : E4 := WithLp.toLp 2 ![x.1,x.2.1,x.2.2.1,x.2.2.2]
def tuple (x : E4) : V := (x 0,x 1,x 2,x 3)
lemma tuple_coords (x : V) : tuple (coords x)=x := rfl
lemma coords_tuple (x : E4) : coords (tuple x)=x := by
  ext i
  fin_cases i <;> rfl
lemma coords_cont : Continuous coords := by
  unfold coords
  apply Continuous.comp (g:=fun f:Fin 4→ℝ => WithLp.toLp 2 f) (by fun_prop)
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop
lemma tuple_cont : Continuous tuple := by
  unfold tuple
  fun_prop
def coordEquiv : V ≃L[ℝ] E4 :=
  { toFun := coords
    invFun := tuple
    left_inv := tuple_coords
    right_inv := coords_tuple
    map_add' := by intro x y; ext i; fin_cases i <;> rfl
    map_smul' := by intro a x; ext i; fin_cases i <;> rfl
    continuous_toFun := coords_cont
    continuous_invFun := tuple_cont }
@[simp] lemma coord_inner (x y : V) : ⟪coordEquiv x,coordEquiv y⟫_ℝ = dot x y := by
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  simp [coordEquiv,coords,dot,Real.inner_apply]
  ring
@[simp] lemma tuple_inner (x y : E4) : dot (coordEquiv.symm x) (coordEquiv.symm y) = ⟪x,y⟫_ℝ := by
  rw [← coord_inner,coordEquiv.apply_symm_apply,coordEquiv.apply_symm_apply]
end
end Larman
