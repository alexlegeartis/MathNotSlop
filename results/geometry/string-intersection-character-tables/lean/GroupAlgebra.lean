import Spectral
import Mathlib.Algebra.MonoidAlgebra.Basic
namespace StringIP
open Matrix Finset
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
local instance (U : Subgroup G) : Fintype U := Fintype.ofFinite U
lemma translations_mul (g h:G) : L (g*h)=L g*L h := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←Matrix.mulVec_mulVec]
  funext i
  simp only [L_mulVec,_root_.mul_inv_rev,mul_assoc]
def translationHom : G→*Matrix G G ℝ where
  toFun := L
  map_one' := L_one
  map_mul' := translations_mul
def reg : MonoidAlgebra ℝ G →ₐ[ℝ] Matrix G G ℝ :=
  MonoidAlgebra.lift ℝ (Matrix G G ℝ) G translationHom
@[simp] lemma reg_single_one (g:G) : reg (MonoidAlgebra.single g (1:ℝ))=L g := by
  rw [reg,MonoidAlgebra.lift_single,one_smul]
  <;> rfl
@[simp] lemma reg_of (g:G) : reg (MonoidAlgebra.of ℝ G g)=L g := by
  change reg (MonoidAlgebra.single g (1:ℝ))=L g
  exact reg_single_one g
lemma reg_coeff (f:MonoidAlgebra ℝ G) (g:G) : reg f g 1=f.coeff g := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,Matrix.add_apply,hx,hy]
  | single a b =>
    rw [reg,MonoidAlgebra.lift_single]
    by_cases e : g=a
    · subst g; simp [translationHom,L,MonoidAlgebra.coeff_single]
    · simp [translationHom,L,MonoidAlgebra.coeff_single,Finsupp.single_apply,e,Ne.symm e]
theorem reg_injective : Function.Injective (reg (G:=G)) := by
  intro f g h
  apply MonoidAlgebra.ext
  ext x
  rw [←reg_coeff,←reg_coeff,h]
lemma trace_L (g:G) : Matrix.trace (L g) = if g=1 then (Nat.card G:ℝ) else 0 := by
  by_cases h:g=1
  · subst g; rw [if_pos rfl,L_one,Matrix.trace_one,Nat.card_eq_fintype_card]
  · rw [if_neg h]
    unfold Matrix.trace Matrix.diag
    apply Finset.sum_eq_zero
    intro i hi
    have H:i≠g*i := by intro e; exact h (mul_right_cancel (show g*i=1*i from e.symm.trans (one_mul i).symm))
    exact if_neg H
def avgAlg (U:Subgroup G) : MonoidAlgebra ℝ G :=
  (Nat.card U:ℝ)⁻¹ • ∑ h:U,MonoidAlgebra.of ℝ G (h:G)
def lapAlg {n:ℕ} (r:Fin n→G) (I:Finset (Fin n)) : MonoidAlgebra ℝ G :=
  ∑ j∈I,(1-MonoidAlgebra.of ℝ G (r j))
lemma reg_avg (U:Subgroup G) : reg (avgAlg U)=P U := by
  simp [avgAlg,P]
lemma reg_lap {n:ℕ} (r:Fin n→G) (I:Finset (Fin n)) : reg (lapAlg r I)=D r I := by
  simp [lapAlg,D]
end
end StringIP
