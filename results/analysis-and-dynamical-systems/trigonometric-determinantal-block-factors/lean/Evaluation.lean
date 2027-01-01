module
public import Symbolic
public import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Polynomial Finset Equiv
namespace TDBF
noncomputable def evalL (x : ℂ) (hx : x≠0) : LC→+*ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 x hx)

theorem evalL_single (x : ℂ) (hx : x≠0) (e : ℤ) (c : ℂ) :
    evalL x hx (AddMonoidAlgebra.single e c)=c*x^e := by
  rw [LaurentPolynomial.single_eq_C_mul_T]
  simp [evalL,Units.val_zpow_eq_zpow_val]

theorem power_zpow_comm (x : ℂ) (hx : x≠0) (a : ℕ) (b : ℤ) :
    (x^a)^b=(x^b)^a := by
  rw [←zpow_natCast x a,←zpow_mul,←zpow_natCast (x^b) a,←zpow_mul,mul_comm (a:ℤ)]

theorem eval_offP (k t n : ℕ) (ht : k=0 ∨ k∣t)
    {i j : Fin (2+k)} (hne : i≠j) :
    evalL ((w^t)^n) (pow_ne_zero _ (pow_ne_zero _ w_nonzero)) (offP k i j)
      = offEntry (rFin k) i j (t*n) := by
  unfold offP
  rw [map_sub,evalL_single,evalL_single,zpow_zero,mul_one,
    power_zpow_comm (w^t) (pow_ne_zero _ w_nonzero),
    ←ratio_pow_tag k t ht i j]
  unfold offEntry A B η
  simp only [pow_add,pow_mul]
  have h : 1-conj (rFin k i)*rFin k j≠0 := sub_ne_zero.mpr (ratio_nonone k hne).symm
  field_simp

noncomputable def evalSignal (k t n : ℕ) : ℂ :=
  (signal k).eval₂ (evalL ((w^t)^n) (pow_ne_zero _ (pow_ne_zero _ w_nonzero))) (2+k+t*n:ℕ)

theorem eval_coeffP (k t n : ℕ) (ht : k=0 ∨ k∣t)
    (σ : Perm (Fin (2+k))) :
    evalL ((w^t)^n) (pow_ne_zero _ (pow_ne_zero _ w_nonzero)) (coeffP k σ) =
      (Equiv.Perm.sign σ : ℂ)*∏ i∈σ.support,offEntry (rFin k) (σ i) i (t*n) := by
  classical
  unfold coeffP
  rw [map_mul,map_prod]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro i hi
    exact eval_offP k t n ht (Equiv.Perm.mem_support.mp hi)

theorem eval_signal (k t n : ℕ) (ht : k=0 ∨ k∣t) :
    evalSignal k t n=(gram (rFin k) (t*n)).det := by
  unfold evalSignal signal
  simp only [Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  rw [determinant_expansion (rFin k) (rFin_unit k) (rFin_inj k)]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [eval_coeffP k t n ht]
  ring

theorem signal_degree_le (k : ℕ) : (signal k).natDegree≤2+k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro d hd
  apply LaurentPolynomial.ext
  intro e
  rw [signal_coeff]
  apply Finset.sum_eq_zero
  intro σ hσ
  have hn : d≠2+k-σ.support.card := by omega
  simp [hn]

theorem coeffP_one (k : ℕ) : coeffP k 1=1 := by simp [coeffP]
theorem signal_top (k : ℕ) : (signal k).coeff (2+k)=1 := by
  apply LaurentPolynomial.ext
  intro e
  rw [signal_coeff]
  rw [Finset.sum_eq_single 1]
  · simp [coeffP_one]
  · intro σ hσ hne
    have hc : σ.support.card≠0 := by
      intro he; exact hne (Equiv.Perm.card_support_eq_zero.mp he)
    have h : 2+k≠2+k-σ.support.card := by omega
    simp [h]
  · simp

theorem signal_monic (k : ℕ) : (signal k).Monic := monic_of_natDegree_le_of_coeff_eq_one _ (signal_degree_le k) (signal_top k)
theorem signal_degree (k : ℕ) : (signal k).natDegree=2+k :=
  natDegree_eq_of_le_of_coeff_ne_zero (signal_degree_le k) (by rw [signal_top]; exact one_ne_zero)

#print axioms TDBF.eval_signal
#print axioms TDBF.signal_monic
end TDBF
