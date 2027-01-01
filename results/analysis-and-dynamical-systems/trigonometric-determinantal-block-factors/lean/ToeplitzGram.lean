module
public import BlockGram
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
open Matrix Polynomial Finset
open scoped Matrix ComplexConjugate BigOperators
namespace TDBF
variable {m n : ℕ}

noncomputable def coeffD (q : ℂ[X]) (m n : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j=> (X^i.val*q).coeff j.val
noncomputable def coeffE (q : ℂ[X]) (m n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j=> (X^i.val*q).coeff (m+j.val)
noncomputable def VandTop (r : Fin m→ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j=>r j ^ i.val
noncomputable def VandRest (r : Fin m→ℂ) (n : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j=>r j ^ (m+i.val)

theorem coeffE_det (q : ℂ[X]) (hq : q.Monic) (hdeg : q.natDegree=m) :
    (coeffE q m n).det=1 := by
  have ht : (coeffE q m n).IsLowerTriangular := by
    intro i j hij
    change i<j at hij
    exact coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_X_pow_mul _ hq.ne_zero,hdeg]
      exact Nat.add_lt_add_left hij m)
  rw [det_of_isLowerTriangular _ ht]
  apply Finset.prod_eq_one
  intro i hi
  change (X^i.val*q).coeff (m+i.val)=1
  rw [coeff_X_pow_mul,←hdeg]
  exact hq.coeff_natDegree

theorem kernel_blocks (q : ℂ[X]) (hq : q.Monic) (hdeg : q.natDegree=m)
    (r : Fin m→ℂ) (hr : ∀ j,q.eval (r j)=0) :
    coeffD q m n * VandTop r+coeffE q m n * VandRest r n=0 := by
  ext i j
  simp only [Matrix.add_apply,Matrix.zero_apply,Matrix.mul_apply,coeffD,coeffE,VandTop,VandRest]
  let f : ℕ→ℂ := fun a=>(X^i.val*q).coeff a*r j^a
  change (∑ a:Fin m,f a.val)+(∑ a:Fin n,f (m+a.val))=0
  rw [Fin.sum_univ_eq_sum_range (n:=m) f,Fin.sum_univ_eq_sum_range (n:=n) (fun a => f (m+a)),←sum_range_add]
  have hdeg' : (X^i.val*q).natDegree<m+n := by
    rw [natDegree_X_pow_mul _ hq.ne_zero,hdeg]
    exact Nat.add_lt_add_left i.isLt m
  change (∑ a∈Finset.range (m+n),(X^i.val*q).coeff a*r j^a)=0
  rw [←eval_eq_sum_range' hdeg']
  simp [hr]

theorem vandtop_det_ne_zero (r : Fin m→ℂ) (hr : Function.Injective r) :
    (VandTop r).det≠0 := by
  have hh : VandTop r=(vandermonde r)ᵀ := by ext i j; rfl
  rw [hh,det_transpose]
  exact det_vandermonde_ne_zero_iff.mpr hr

noncomputable def coeffMat (q : ℂ[X]) (m n : ℕ) : Matrix (Fin n) (Fin m⊕Fin n) ℂ :=
  catCols (coeffD q m n) (coeffE q m n)
noncomputable def vandMat (r : Fin m→ℂ) (n : ℕ) : Matrix (Fin m⊕Fin n) (Fin m) ℂ :=
  catRows (VandTop r) (VandRest r n)
noncomputable def gram (r : Fin m→ℂ) (n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  (vandMat r n)ᴴ*vandMat r n

theorem coeff_determinant (q : ℂ[X]) (hq : q.Monic) (hdeg : q.natDegree=m)
    (r : Fin m→ℂ) (hinj : Function.Injective r) (hr : ∀ j,q.eval (r j)=0) :
    ((coeffMat q m n)*(coeffMat q m n)ᴴ).det =
      (gram r n).det / (conj ((VandTop r).det)*(VandTop r).det) := by
  apply (eq_div_iff (mul_ne_zero (by simpa using vandtop_det_ne_zero r hinj) (vandtop_det_ne_zero r hinj))).mpr
  change ((coeffMat q m n)*(coeffMat q m n)ᴴ).det * (star ((VandTop r).det) * (VandTop r).det) = _
  rw [←Matrix.det_conjTranspose,←Matrix.det_mul]
  exact complementary_gram _ _ _ _ (coeffE_det q hq hdeg) (kernel_blocks q hq hdeg r hr)

theorem gram_entry (r : Fin m→ℂ) (n : ℕ) (i j : Fin m) :
    gram r n i j=∑ a∈Finset.range (m+n),(conj (r i)*r j)^a := by
  unfold gram vandMat
  rw [catRows_star,cat_mul]
  change (∑ a : Fin m, conj (r i ^ a.val) * r j ^ a.val) +
    (∑ a : Fin n, conj (r i ^ (m+a.val)) * r j ^ (m+a.val)) = _
  simp only [map_pow,←mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun a => (conj (r i)*r j)^a),
    Fin.sum_univ_eq_sum_range (fun a => (conj (r i)*r j)^(m+a)),←sum_range_add]

theorem gram_diag (r : Fin m→ℂ) (hu : ∀ j,conj (r j)*r j=1) (n : ℕ) (i : Fin m) :
    gram r n i i=(m+n:ℕ) := by
  rw [gram_entry,hu]
  simp
theorem geom_formula (z : ℂ) (hz : z≠1) (L : ℕ) :
    ∑ a∈Finset.range L,z^a=(1-z^L)/(1-z) := by
  apply (eq_div_iff (sub_ne_zero.mpr hz.symm)).mpr
  rw [mul_sub,mul_one]
  have hh := geom_sum_mul z L
  linear_combination -hh
theorem gram_offdiag (r : Fin m→ℂ) (hu : ∀ j,conj (r j)*r j=1)
    (hinj : Function.Injective r) (n : ℕ) {i j : Fin m} (hne : i≠j) :
    gram r n i j=(1-(conj (r i)*r j)^(m+n))/(1-conj (r i)*r j) := by
  rw [gram_entry,geom_formula]
  intro h
  have hh : conj (r i)*r j=conj (r i)*r i := h.trans (hu i).symm
  have hn : conj (r i)≠0 := by intro h0; have := hu i; simp [h0] at this
  exact hne (hinj (mul_left_cancel₀ hn hh).symm)
#print axioms TDBF.coeff_determinant
#print axioms TDBF.gram_offdiag
end TDBF
