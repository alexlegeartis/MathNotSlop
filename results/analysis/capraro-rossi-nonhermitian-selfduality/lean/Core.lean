import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic
namespace Radius269
open Complex
open scoped ComplexConjugate Topology
abbrev V := ℂ × ℂ
noncomputable def sq (x : V) : ℝ := normSq x.1 + normSq x.2
noncomputable def form (x y : V) : ℂ :=
  conj (x.1-x.2)*y.1 + conj (x.1+x.2)*y.2
def J (x : V) : V := (-x.2,x.1)
def C (x : V) : V := (conj x.1,conj x.2)
def D (x : V) : V := (x.1,-x.2)
lemma J_J x : J (J x) = -x := by ext <;> simp [J]
lemma C_C x : C (C x) = x := by ext <;> simp [C]
lemma C_J x : C (J x) = J (C x) := by ext <;> simp [J,C]
lemma J_smul (c : ℂ) x : J (c • x) = c • J x := by ext <;> simp [J]
lemma C_smul (c : ℂ) x : C (c • x) = conj c • C x := by ext <;> simp [C]
lemma J_cont : Continuous J := by unfold J; fun_prop
lemma C_cont : Continuous C := by unfold C; fun_prop
lemma form_cont : Continuous (fun p : V × V => form p.1 p.2) := by
  unfold form
  fun_prop
lemma form_cont1 (y : V) : Continuous (fun x => form x y) :=
  form_cont.comp (continuous_id.prodMk continuous_const)
lemma form_cont2 (x : V) : Continuous (fun y => form x y) :=
  form_cont.comp (continuous_const.prodMk continuous_id)
lemma form_add1 (x y z : V) : form (x+y) z = form x z + form y z := by
  simp [form]; ring
lemma form_add2 (x y z : V) : form x (y+z) = form x y + form x z := by
  simp [form]; ring
lemma form_smul1 (c : ℂ) (x y : V) : form (c • x) y = conj c * form x y := by
  simp [form]; ring
lemma form_smul2 (c : ℂ) (x y : V) : form x (c • y) = c * form x y := by
  simp [form]; ring
@[simp] lemma form_zero1 (x : V) : form 0 x = 0 := by simp [form]
@[simp] lemma form_zero2 (x : V) : form x 0 = 0 := by simp [form]
lemma form_J1 (x y : V) : form (J x) y = -form x (J y) := by simp [J,form]; ring
lemma form_C1 (x y : V) : form (C x) y = conj (form x (C y)) := by simp [C,form]
lemma form_JJ (x y : V) : form (J x) (J y) = form x y := by simp [J,form]; ring
lemma form_CC (x y : V) : form (C x) (C y) = conj (form x y) := by simp [C,form]
lemma form_swap (x y : V) : form y x = -conj (form (J x) y) := by
  simp [J,form]
  ring
lemma form_re x : (form x x).re = sq x := by
  simp [form,sq,Complex.normSq_apply,Complex.mul_re]; ring
lemma form_im x : (form x x).im = 2*(conj x.1*x.2).im := by
  simp [form,Complex.mul_im]; ring
lemma sq_nonneg' x : 0 ≤ sq x := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
lemma sq_pos {x : V} (hx : x ≠ 0) : 0 < sq x := by
  unfold sq
  by_contra! h
  have a := normSq_nonneg x.1
  have b := normSq_nonneg x.2
  have A : x.1 = 0 := normSq_eq_zero.mp (by linarith)
  have B : x.2 = 0 := normSq_eq_zero.mp (by linarith)
  exact hx (Prod.ext A B)
lemma sq_le_form x : sq x ≤ ‖form x x‖ := by rw [← form_re]; exact Complex.re_le_norm _
lemma form_J_self x : form x (J x) = conj (form x x) := by
  simp [J,form]; ring
lemma form_C_self x : form x (C x) = conj (x.1^2+x.2^2) := by
  simp [C,form,pow_two]; ring
lemma form_JC_self x : form x (J (C x)) = conj (x.1^2+x.2^2) := by
  simp [J,C,form,pow_two]; ring
lemma norm_square_sum (x : V) : ‖x.1^2+x.2^2‖ ≤ sq x := by
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_pow,Complex.sq_norm,sq]
lemma norm_form_C_self x : ‖form x (C x)‖ ≤ sq x := by
  rw [form_C_self,Complex.norm_conj]; exact norm_square_sum x
lemma norm_form_JC_self x : ‖form x (J (C x))‖ ≤ sq x := by
  rw [form_JC_self,Complex.norm_conj]; exact norm_square_sum x
lemma norm_J1 x y : ‖form (J x) y‖ = ‖form x (J y)‖ := by rw [form_J1,norm_neg]
lemma norm_C1 x y : ‖form (C x) y‖ = ‖form x (C y)‖ := by rw [form_C1,Complex.norm_conj]
lemma form_axis1 x : form x (1,0) = conj (x.1-x.2) := by simp [form]
lemma form_axis2 x : form x (0,1) = conj (x.1+x.2) := by simp [form]
lemma norm_le_sq {z : ℂ} (h : ‖z‖ ≤ 1) : normSq z ≤ 1 := by
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]
lemma sq_le_norm1 {z : ℂ} (h : normSq z ≤ 1) : ‖z‖ ≤ 1 := by
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg z]
lemma maximal_axes (x : V) (hs : sq x=1) (h1 : ‖form x (1,0)‖≤1)
    (h2 : ‖form x (0,1)‖≤1) (hh : ‖form x x‖≤1) :
    x.2 = 0 ∨ x.1 = 0 := by
  rw [form_axis1,Complex.norm_conj] at h1
  rw [form_axis2,Complex.norm_conj] at h2
  have a := norm_le_sq h1
  have b := norm_le_sq h2
  have c := norm_le_sq hh
  have re : (conj x.1*x.2).re = 0 := by
    simp [sq,Complex.normSq_apply,Complex.mul_re] at hs a b ⊢
    nlinarith
  have Im : (conj x.1*x.2).im = 0 := by
    rw [Complex.normSq_apply,form_re,hs,form_im] at c
    nlinarith [sq_nonneg ((conj x.1*x.2).im)]
  have E : conj x.1*x.2=0 := Complex.ext (by simpa using re) (by simpa using Im)
  rcases mul_eq_zero.mp E with e|e
  · right
    simpa using congrArg (starRingEnd ℂ) e
  · exact Or.inl e
end Radius269
