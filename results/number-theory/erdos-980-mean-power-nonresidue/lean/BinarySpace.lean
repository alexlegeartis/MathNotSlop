import RelationClassification
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Erd980

open Finset
open scoped BigOperators

abbrev Binary (j : ℕ) := Fin j → ZMod 2

lemma binary_val_sum (a b : ZMod 2) : a.val+b.val = (a+b).val+2*(a.val*b.val) := by
  have h : ∀ a b : ZMod 2, a.val+b.val = (a+b).val+2*(a.val*b.val) := by decide
  exact h a b

lemma binary_eq_zero_or_one (a : ZMod 2) : a=0 ∨ a=1 := by
  have h : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  exact h a

lemma binary_product_mul {j : ℕ} (q : Fin j → ℕ) (b c : Binary j) :
    primeProduct q (fun i => (b i).val) * primeProduct q (fun i => (c i).val) =
      primeProduct q (fun i => ((b+c) i).val) * (primeProduct q (fun i => (b i).val*(c i).val))^2 := by
  rw [← primeProduct_mul_exponent]
  unfold primeProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply, ← pow_add]
  rw [binary_val_sum]

lemma binary_relation_zero (F : IntermediateField ℚ ℂ) {j : ℕ} {q : Fin j → ℕ}
    (hq : ∀ i, (q i).Prime) : BinaryRelation F q 0 := by
  unfold BinaryRelation
  rw [← relation_iff_positiveRoot_mem F (by decide : (2:ℕ)≠0) (IsPrimitiveRoot.neg_one 0 (by decide)) (neg_mem (one_mem F)) hq]
  exact ⟨1,by simp [primeProduct]⟩

lemma binary_relation_add (F : IntermediateField ℚ ℂ) {j : ℕ} {q : Fin j → ℕ}
    (hq : ∀ i, (q i).Prime) {b c : Binary j} (hb : BinaryRelation F q b) (hc : BinaryRelation F q c) :
    BinaryRelation F q (b+c) := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have he (v : Binary j) := relation_iff_positiveRoot_mem F (by decide : (2:ℕ)≠0) hζ
    (neg_mem (one_mem F)) hq (fun i => (v i).val)
  obtain ⟨x,hx⟩ := (he b).mpr hb
  obtain ⟨y,hy⟩ := (he c).mpr hc
  apply (he (b+c)).mp
  let r := primeProduct q (fun i => (b i).val*(c i).val)
  have hr : r ≠ 0 := (primeProduct_pos hq _).ne'
  have hmap : algebraMap ℚ F r ≠ 0 := (map_ne_zero (algebraMap ℚ F)).mpr hr
  refine ⟨x*y/(algebraMap ℚ F r),?_⟩
  rw [div_pow, mul_pow, hx, hy]
  apply (div_eq_iff (pow_ne_zero 2 hmap)).mpr
  simpa only [map_mul, map_pow, r] using congrArg (algebraMap ℚ F) (binary_product_mul q b c)

/-- The selected squareclasses form the actual binary subspace, not merely a set
assumed to have a linear description. -/
noncomputable def squareSpace (F : IntermediateField ℚ ℂ) {j : ℕ} {q : Fin j → ℕ}
    (hq : ∀ i, (q i).Prime) : Submodule (ZMod 2) (Binary j) where
  carrier := {b | BinaryRelation F q b}
  zero_mem' := binary_relation_zero F hq
  add_mem' := binary_relation_add F hq
  smul_mem' r b hb := by
    rcases binary_eq_zero_or_one r with hr|hr
    · simpa [hr] using binary_relation_zero F hq
    · simpa [hr] using hb

@[simp] lemma mem_squareSpace (F : IntermediateField ℚ ℂ) {j : ℕ} {q : Fin j → ℕ}
    (hq : ∀ i, (q i).Prime) (b : Binary j) : b ∈ squareSpace F hq ↔ BinaryRelation F q b := Iff.rfl

end Erd980
