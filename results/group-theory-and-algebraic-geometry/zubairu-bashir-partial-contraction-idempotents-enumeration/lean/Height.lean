import ShapeCount
import Counts
import OnePower
namespace ZB
open Finset Polynomial
noncomputable section
variable {R : Type*} [CommSemiring R]

def heightPoly (n r : ℕ) (v:R) : R :=
  ∑ f : GoodMap n, if (imageSet f.val).card=r then v^occupied f.val else 0

lemma height_coeff (n r : ℕ) (v:R) :
    (countPoly n (Polynomial.X : Polynomial R) (Polynomial.C v)).coeff r = heightPoly n r v := by
  classical
  unfold countPoly heightPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro f hf
  rw [← map_pow,Polynomial.X_pow_eq_monomial,Polynomial.monomial_mul_C,one_mul,Polynomial.coeff_monomial]

lemma height_byFixed (n r : ℕ) (v:R) :
    heightPoly n r v = ∑ S : Finset (Fin n), if S.card=r then byFixed S v else 0 := by
  classical
  unfold heightPoly byFixed
  rw [← (fixFibEquiv n).symm.sum_comp,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S hS
  have he (f:MapAt n S) : (imageSet f.val).card=S.card := by
    rw [image_fixed f.val f.property.2.1,f.property.2.2]
  simp only [fixFibEquiv,Equiv.coe_fn_symm_mk,he]
  split <;> simp_all

lemma height_shapes (n r : ℕ) (v:R) :
    heightPoly n r v = (if r=0 then 1 else 0) +
      ∑ D : Fin n, ∑ l : Fin (n-D.val), ∑ T : Shape D.val,
        if T.val.card=r then shapeTerm T l.val (n-1-D.val-l.val) 1 v else 0 := by
  classical
  rw [height_byFixed,← (nzEquiv n).sum_comp,Fintype.sum_option]
  change (if (∅ : Finset (Fin n)).card=r then byFixed ∅ v else 0) +
      (∑ S : NZSet n, if S.val.card=r then byFixed S.val v else 0)=_
  rw [card_empty,byFixed_empty,← (placeEquiv n).sum_comp]
  congr 1
  · simp [eq_comm]
  change (∑ p : ShapeChoice n, if (placeChoice n p).val.card=r then byFixed (placeChoice n p).val v else 0)=_
  simp only [Fintype.sum_sigma,placeChoice,place_card]
  apply Finset.sum_congr rfl
  intro D hD
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro T hT
  by_cases h : T.val.card=r
  · rw [if_pos h,if_pos h]
    have he : fixedTerm (place D l T).val (1:R) v=byFixed (place D l T).val v := by
      rw [fixedTerm,dif_pos (place D l T).property,one_mul,byFixed_nonempty (place D l T).val (place D l T).property]
    rw [← he,fixedTerm_place]
  · simp [h]

lemma singleton_state (n : ℕ) (j : Fin n) : Subsingleton (State ({j}:Finset (Fin n))) := by
  constructor
  intro a b
  apply Subtype.ext
  exact (mem_singleton.mp a.property).trans (mem_singleton.mp b.property).symm
lemma fixed_singleton (n : ℕ) (j : Fin n) (v:R) : byFixed ({j}:Finset (Fin n)) v=v*(1+v)^(n-1) := by
  let S : Finset (Fin n) := {j}
  have h : S.Nonempty := singleton_nonempty j
  haveI : Subsingleton (State S) := singleton_state n j
  have hl : leftLen S h=j.val := by simp [S,leftLen,label,lo]
  have hr : rightLen S h=n-1-j.val := by simp [S,rightLen,label,hi]
  rw [byFixed_nonempty S h,onePower,onePower,← pow_add,hl,hr]
  have hc : S.card=1 := by simp [S]
  rw [hc,pow_one]
  have he : j.val+(n-1-j.val)=n-1 := by have H := j.isLt; omega
  rw [he]

theorem rank_one_width (n : ℕ) (v:R) :
    heightPoly n 1 v = (n:R)*v*(1+v)^(n-1) := by
  classical
  rw [height_byFixed,← Finset.sum_filter]
  have he : ((univ : Finset (Finset (Fin n))).filter fun S => S.card=1) = univ.image (fun j:Fin n=>({j}:Finset (Fin n))) := by
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_image]
    rw [card_eq_one]
    exact ⟨fun ⟨j,hj⟩=>⟨j,hj.symm⟩,fun ⟨j,hj⟩=>⟨j,hj.symm⟩⟩
  rw [he,Finset.sum_image]
  · simp_rw [fixed_singleton]
    simp [nsmul_eq_mul,mul_assoc]
  · intro j hj k hk he
    simpa using he

end
end ZB
