import Width
import TailCount
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
namespace ZB
open Finset
noncomputable section
variable {R : Type*} [CommSemiring R]

def byFixed {n : ℕ} (S : Finset (Fin n)) (v:R) : R := ∑ f : MapAt n S, v ^ occupied f.val

def fixFibEquiv (n : ℕ) : GoodMap n ≃ (Σ S : Finset (Fin n),MapAt n S) where
  toFun f := ⟨fixSet f.val,⟨f.val,f.property.1,f.property.2,rfl⟩⟩
  invFun p := ⟨p.2.val,p.2.property.1,p.2.property.2.1⟩
  left_inv f := rfl
  right_inv := by
    rintro ⟨S,⟨f,hf,hi,hs⟩⟩
    subst S; rfl

def emptyFiber (n : ℕ) : MapAt n (∅ : Finset (Fin n)) := by
  refine ⟨fun _ => none,?_,?_,?_⟩
  · intro i j p q h; contradiction
  · apply (idem_iff _).mpr; intro i j h; contradiction
  · ext x; simp [fixSet]

def emptyFiberEquiv (n : ℕ) : Unit ≃ MapAt n (∅ : Finset (Fin n)) where
  toFun _ := emptyFiber n
  invFun _ := ()
  left_inv := by intro x; cases x; rfl
  right_inv := by
    intro f
    apply Subtype.ext
    exact (empty_of_fix_empty f.property.2.1 f.property.2.2).symm

@[simp] lemma byFixed_empty (n : ℕ) (v:R) : byFixed (∅ : Finset (Fin n)) v=1 := by
  unfold byFixed
  rw [← (emptyFiberEquiv n).sum_comp]
  simp
  change v ^ occupied (fun _ : Fin n => (none : Option (Fin n))) = 1
  rw [occupied_empty,pow_zero]

lemma byFixed_nonempty {n : ℕ} (S : Finset (Fin n)) (h : S.Nonempty) (v:R) :
    byFixed S v=v^S.card * (tailPoly (label S) (lo S h) (leftLen S h) v * tailPoly (label S) (hi S h) (rightLen S h) v) := by
  unfold byFixed
  have he : (∑ f : MapAt n S, v ^ occupied f.val) = ∑ p : LeftTail S h × RightTail S h, v ^ occupied (mergeVal S h p.1 p.2) :=
    ((splitEquiv S h).symm.sum_comp (fun f:MapAt n S => v ^ occupied f.val)).symm
  rw [he]
  simp_rw [occupied_merge,pow_add]
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc,← Finset.mul_sum]
  simp only [tailPoly]
  rw [← Finset.sum_mul]

/-- The bivariate height/width polynomial, with actual partial maps as terms. -/
def countPoly (n : ℕ) (u v:R) : R :=
  ∑ f : GoodMap n, u^(imageSet f.val).card * v^(occupied f.val)

/-- Evaluate the finite coefficient formula by selecting a fixed set. -/
def fixedTerm {n : ℕ} (S : Finset (Fin n)) (u v:R) : R :=
  if h : S.Nonempty then (u*v)^S.card * (tailPoly (label S) (lo S h) (leftLen S h) v * tailPoly (label S) (hi S h) (rightLen S h) v) else 1

theorem count_fixed_sets (n : ℕ) (u v:R) : countPoly n u v = ∑ S : Finset (Fin n), fixedTerm S u v := by
  classical
  unfold countPoly
  have he : (∑ f : GoodMap n, u^(imageSet f.val).card * v^occupied f.val) =
      ∑ p : (Σ S : Finset (Fin n),MapAt n S), u^p.1.card * v^occupied p.2.val := by
    rw [← (fixFibEquiv n).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro p hp
    change u^(imageSet p.2.val).card * v^occupied p.2.val = _
    rw [image_fixed p.2.val p.2.property.2.1,p.2.property.2.2]
  rw [he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S hS
  change (∑ f : MapAt n S, u^S.card * v^occupied f.val) = _
  rw [← Finset.mul_sum]
  change u^S.card * byFixed S v = fixedTerm S u v
  by_cases hs : S.Nonempty
  · rw [byFixed_nonempty S hs,fixedTerm,dif_pos hs,mul_pow,mul_assoc]
  · have hs' : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    simp [fixedTerm]

@[simp] lemma count_one (n : ℕ) : countPoly n (1:ℕ) 1=Fintype.card (GoodMap n) := by simp [countPoly]

end
end ZB
