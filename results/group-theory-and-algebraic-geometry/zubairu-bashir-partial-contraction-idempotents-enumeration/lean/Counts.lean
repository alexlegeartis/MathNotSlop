import Global
import Mathlib.Algebra.Polynomial.Coeff
namespace ZB
open Finset Polynomial
noncomputable section

/-- The actual number of partial-contraction idempotents of image size r and
    domain size k. -/
def widthCount (n r k : ℕ) : ℕ := by
  classical
  exact (univ.filter fun f : GoodMap n => (imageSet f.val).card=r ∧ occupied f.val=k).card

lemma height_le_width {n : ℕ} (f : GoodMap n) : (imageSet f.val).card≤occupied f.val := by
  rw [image_fixed f.val f.property.2]
  apply card_le_card
  intro x hx
  simp only [mem_fixSet] at hx
  simp [occupied,hx]
lemma width_le_n {n : ℕ} (f : GoodMap n) : occupied f.val≤n := by
  exact (card_filter_le _ _).trans_eq (Fintype.card_fin n)

lemma height_identity {n : ℕ} (f : GoodMap n) (h : (imageSet f.val).card=n) : f.val=fun i=>some i := by
  have he : fixSet f.val=univ := by
    apply eq_univ_of_card
    rw [← image_fixed f.val f.property.2,h,Fintype.card_fin]
  funext i
  exact (mem_fixSet f.val i).mp (he ▸ mem_univ i)

/-- Reading the two polynomial coefficients gives exactly the individual
    count, rather than only its total evaluation at u=v=1. -/
theorem width_coeff (n r k : ℕ) :
    (((countPoly n (Polynomial.X : Polynomial (Polynomial ℕ)) (Polynomial.C (Polynomial.X : Polynomial ℕ))).coeff r).coeff k) = widthCount n r k := by
  classical
  unfold countPoly widthCount
  simp only [Polynomial.finsetSum_coeff]
  have he : (∑ f : GoodMap n, if (imageSet f.val).card=r ∧ occupied f.val=k then (1:ℕ) else 0) = (univ.filter fun f : GoodMap n => (imageSet f.val).card=r ∧ occupied f.val=k).card := by simp
  rw [← he]
  apply Finset.sum_congr rfl
  intro f hf
  let a := (imageSet f.val).card
  let b := occupied f.val
  change (((Polynomial.X : Polynomial (Polynomial ℕ))^a * (Polynomial.C Polynomial.X)^b).coeff r).coeff k = if a=r ∧ b=k then 1 else 0
  have hM : (Polynomial.X : Polynomial (Polynomial ℕ))^a * (Polynomial.C Polynomial.X)^b = Polynomial.monomial a ((Polynomial.X : Polynomial ℕ)^b) := by
    rw [← map_pow,Polynomial.X_pow_eq_monomial,Polynomial.monomial_mul_C,one_mul]
  rw [hM,Polynomial.coeff_monomial]
  by_cases ha : a=r <;> by_cases hb : b=k <;> simp [ha,hb,eq_comm,Polynomial.coeff_X_pow] <;> try exact Ne.symm hb

@[simp] lemma count_n0 {R : Type*} [CommSemiring R] (u v:R) : countPoly 0 u v=1 := by
  rw [count_fixed_sets]
  have he (S:Finset (Fin 0)) : S=∅ := by ext x; exact (Fin.elim0 x)
  simp_rw [he]
  simp [fixedTerm]

end
end ZB
