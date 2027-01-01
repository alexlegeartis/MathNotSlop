import Bounded
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace SignedExtrema
open scoped BigOperators
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable

/-- u-polynomial with coefficient ring R, and q any element (in particular an indeterminate). -/
def J {R : Type*} [CommSemiring R] (S : Finset Pattern) (n : ℕ) (q : R) : R[X] :=
  ∑ w : Word n, if wordAvoids S w then C (q^major w)*X^dcount w else 0

def geometric {R : Type*} [CommSemiring R] (L n : ℕ) (q : R) : R[X] :=
  ∏ i : Fin (n+1), ∑ k : Fin (L+1), (C (q^i.val)*X)^k.val

theorem geometric_expand {R : Type*} [CommSemiring R] (L n : ℕ) (q : R) :
    geometric L n q = ∑ e : GapVec L n, C (q^gapWeight e)*X^gapSum e := by
  unfold geometric
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [mul_pow,← map_pow,← pow_mul]
  rw [Finset.prod_mul_distrib,← map_prod,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
  rfl

theorem J_geometric_expand {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (L n : ℕ) (q : R) :
    J S n q * geometric L n q =
      ∑ w : Word n, ∑ e : GapVec L n,
        if wordAvoids S w then C (q^(major w+gapWeight e))*X^(dcount w+gapSum e) else 0 := by
  rw [J,geometric_expand,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : wordAvoids S w
  · simp only [h,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [mul_mul_mul_comm,← map_mul,← pow_add,← pow_add]
  · simp [h]

theorem coeff_J_geometric {R : Type*} [CommSemiring R] (S : Finset Pattern)
    {m L : ℕ} (hm : m≤L) (n : ℕ) (q : R) :
    (J S n q * geometric L n q).coeff m = A S m n q := by
  rw [J_geometric_expand,A_gap_cutoff S hm n q]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : wordAvoids S w
  · simp only [h,if_true,true_and,coeff_C_mul_X_pow]
    by_cases heq : dcount w+gapSum e=m
    · rw [if_pos heq,if_pos heq.symm]
    · rw [if_neg heq,if_neg (Ne.symm heq)]
  · simp [h]

def boundedA {R : Type*} [CommSemiring R] (S : Finset Pattern) (n L : ℕ) (q : R) : R[X] :=
  ∑ m ∈ Finset.range (L+1), C (A S m n q)*X^m

theorem coeff_boundedA {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (n : ℕ) {L m : ℕ} (hm : m≤L) (q : R) :
    (boundedA S n L q).coeff m = A S m n q := by
  simp [boundedA,Polynomial.finsetSum_coeff,coeff_C_mul_X_pow,Finset.mem_range.mpr (Nat.lt_succ_of_le hm)]

def agree {R : Type*} [Semiring R] (L : ℕ) (p r : R[X]) : Prop :=
  ∀ m≤L, p.coeff m = r.coeff m

theorem agree_mul {R : Type*} [Semiring R] (L : ℕ) {p p' r r' : R[X]}
    (hp : agree L p p') (hr : agree L r r') : agree L (p*r) (p'*r') := by
  intro m hm
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have h := Finset.mem_antidiagonal.mp hx
  rw [hp x.1 (by omega),hr x.2 (by omega)]

theorem agree_refl {R : Type*} [Semiring R] (L : ℕ) (p : R[X]) : agree L p p := by
  intro m hm
  rfl

theorem agree_prod {R I : Type*} [CommSemiring R] (L : ℕ) (s : Finset I)
    (f g : I → R[X]) (h : ∀ i ∈ s, agree L (f i) (g i)) :
    agree L (∏ i ∈ s,f i) (∏ i ∈ s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agree]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact agree_mul L (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def denominator {R : Type*} [CommRing R] (n : ℕ) (q : R) : R[X] :=
  ∏ i : Fin (n+1), (1-C (q^i.val)*X)

theorem geometric_cancel {R : Type*} [CommRing R] (L n : ℕ) (q : R) :
    agree L (denominator n q * geometric L n q) 1 := by
  unfold denominator geometric
  rw [← Finset.prod_mul_distrib]
  have H (i : Fin (n+1)) :
      agree L ((1-C (q^i.val)*X) * ∑ k : Fin (L+1), (C (q^i.val)*X)^k.val) (1 : R[X]) := by
    have he : (1-C (q^i.val)*X) * ∑ k : Fin (L+1), (C (q^i.val)*X)^k.val =
        1-(C (q^i.val)*X)^(L+1) := by
      rw [Fin.sum_univ_eq_sum_range]
      rw [mul_comm]
      exact geom_sum_mul_neg _ _
    rw [he]
    intro m hm
    rw [coeff_sub,mul_pow,← map_pow,coeff_C_mul_X_pow,if_neg (by omega),sub_zero]
  have h := agree_prod L (Finset.univ : Finset (Fin (n+1)))
    (fun i => (1-C (q^i.val)*X) * ∑ k : Fin (L+1), (C (q^i.val)*X)^k.val)
    (fun _ => (1 : R[X])) (fun i _ => H i)
  simpa using h

/-- Exact recovery of every coefficient with u-degree at most n using m=0,...,n only. -/
theorem joint_recovery {R : Type*} [CommRing R] (S : Finset Pattern) (n : ℕ) (q : R)
    {m : ℕ} (hm : m≤n) :
    (denominator n q * boundedA S n n q).coeff m = (J S n q).coeff m := by
  have h : agree n (boundedA S n n q) (J S n q * geometric n n q) := by
    intro k hk
    rw [coeff_boundedA S n hk q, coeff_J_geometric S hk n q]
  calc
    _ = (denominator n q * (J S n q * geometric n n q)).coeff m :=
      agree_mul n (agree_refl n _) h m hm
    _ = (J S n q * (denominator n q * geometric n n q)).coeff m := by ac_rfl
    _ = (J S n q * 1).coeff m :=
      agree_mul n (agree_refl n _) (geometric_cancel n n q) m hm
    _ = _ := by simp

theorem J_support {R : Type*} [CommSemiring R] (S : Finset Pattern) (n : ℕ) (q : R)
    {k : ℕ} (hk : n<k) : (J S n q).coeff k=0 := by
  unfold J
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro w hw
  by_cases h : wordAvoids S w
  · have hne : k ≠ dcount w := by have hd := dcount_le w; omega
    rw [if_pos h,coeff_C_mul_X_pow,if_neg hne]
  · simp [h]

theorem J_major_eval {R : Type*} [CommSemiring R] (S : Finset Pattern) (n : ℕ) (q : R) :
    Polynomial.eval 1 (J S n q) =
      ∑ w : Word n, if wordAvoids S w then q^major w else 0 := by
  unfold J
  simp only [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : wordAvoids S w <;> simp [h]

#print axioms joint_recovery
#print axioms J_support
#print axioms J_major_eval
end
end SignedExtrema
