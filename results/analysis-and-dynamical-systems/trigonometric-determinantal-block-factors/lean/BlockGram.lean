module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring

@[expose] public section
open Matrix
open scoped Matrix ComplexConjugate
namespace TDBF
def catCols {i j k : Type*} (D : Matrix i j ℂ) (E : Matrix i k ℂ) : Matrix i (j⊕k) ℂ :=
  fun a b => Sum.elim (D a) (E a) b
def catRows {i j k : Type*} (A : Matrix i k ℂ) (B : Matrix j k ℂ) : Matrix (i⊕j) k ℂ :=
  fun a b => Sum.elim (fun c=>A c b) (fun c=>B c b) a
theorem cat_mul {i j k l : Type*} [Fintype j] [Fintype k]
    (D : Matrix i j ℂ) (E : Matrix i k ℂ) (A : Matrix j l ℂ) (B : Matrix k l ℂ) :
    catCols D E * catRows A B=D*A+E*B := by
  ext a b
  simp [catCols,catRows,Matrix.mul_apply,Fintype.sum_sum_type]
theorem catCols_star {i j k : Type*} (D : Matrix i j ℂ) (E : Matrix i k ℂ) :
    (catCols D E)ᴴ=catRows Dᴴ Eᴴ := by
  ext a b
  cases a <;> rfl
theorem catRows_star {i j k : Type*} (D : Matrix i k ℂ) (E : Matrix j k ℂ) :
    (catRows D E)ᴴ=catCols Dᴴ Eᴴ := by
  ext a b
  cases b <;> rfl

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Complementary block Gram determinant identity, without assuming
the top root matrix is invertible. -/
theorem complementary_gram (D : Matrix n m ℂ) (E : Matrix n n ℂ)
    (A : Matrix m m ℂ) (B : Matrix n m ℂ)
    (hE : E.det=1) (hker : D*A+E*B=0) :
    ((catCols D E)*(catCols D E)ᴴ).det * (Aᴴ*A).det =
      ((catRows A B)ᴴ*(catRows A B)).det := by
  let M := E⁻¹*D
  have hu : IsUnit E.det := by rw [hE]; exact isUnit_one
  have hd : D=E*M := (E.mul_nonsing_inv_cancel_left D hu).symm
  have hb : B=-(M*A) := by
    have hh := congrArg (fun Z => E⁻¹*Z) hker
    rw [Matrix.mul_add,←Matrix.mul_assoc, E.nonsing_inv_mul_cancel_left B hu,Matrix.mul_zero] at hh
    exact eq_neg_of_add_eq_zero_right hh
  have h1 : (catCols D E)*(catCols D E)ᴴ=E*(1+M*Mᴴ)*Eᴴ := by
    rw [catCols_star,cat_mul,hd]
    simp only [conjTranspose_mul, Matrix.mul_add, Matrix.mul_one,Matrix.add_mul]
    rw [Matrix.mul_assoc E M, ←Matrix.mul_assoc M Mᴴ Eᴴ,←Matrix.mul_assoc E (M*Mᴴ),add_comm]
  have h2 : (catRows A B)ᴴ*(catRows A B)=Aᴴ*(1+Mᴴ*M)*A := by
    rw [catRows_star,cat_mul,hb]
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,Matrix.neg_mul,
      Matrix.mul_neg,neg_neg,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  rw [h1,h2]
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,hE,star_one,one_mul,mul_one]
  rw [Matrix.det_one_add_mul_comm M Mᴴ]
  ring

#print axioms TDBF.complementary_gram
end TDBF
