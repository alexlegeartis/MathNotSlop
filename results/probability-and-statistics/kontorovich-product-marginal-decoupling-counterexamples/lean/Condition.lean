import Base
import Mathlib.Algebra.BigOperators.Field
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

/-- Conditioning on the full fiber of an actual finite observation. -/
def restrictWeight {X Y : Type*} (w : Weight X) (f : X→Y) (z : Y) (x : X) : ℝ := by
  classical
  exact if f x=z then w x else 0

def conditional {X Y : Type*} [Fintype X] (w : Weight X) (f : X→Y) (z : Y) (x : X) : ℝ :=
  restrictWeight w f z x / pushWeight w f z

theorem restrict_sum {X Y : Type*} [Fintype X] (w : Weight X) (f : X→Y) (z : Y) :
    ∑x,restrictWeight w f z x=pushWeight w f z := by
  classical
  rfl

theorem conditional_valid {X Y : Type*} [Fintype X] {w : Weight X} (hw : Valid w)
    (f : X→Y) (z : Y) (hz : 0<pushWeight w f z) : Valid (conditional w f z) := by
  classical
  refine ⟨fun x=>div_nonneg ?_ hz.le,?_⟩
  · unfold restrictWeight; split_ifs <;> simp [hw.1 x]
  · unfold conditional
    rw [←Finset.sum_div,restrict_sum,div_self hz.ne']

theorem conditional_posprefix_valid {X Y : Type*} [Fintype X] {w : Weight X} (hw : FullSupport w)
    (f : X→Y) (x : X) : Valid (conditional w f (f x)) :=
  conditional_valid hw.1 f _ (push_pos_fiber hw f x)

theorem conditional_const {X Y : Type*} [Fintype X] [DecidableEq Y] {w : Weight X}
    (hw : Valid w) (z : Y) : conditional w (fun _=>z) z=w := by
  funext x
  simp [conditional,restrictWeight,push_const hw]

theorem restrict_product {I X Y : Type*} [Fintype I] [DecidableEq I]
    (w : I→Weight X) (f : I→X→Y) (z : I→Y) (x : I→X) :
    restrictWeight (productWeight w) (fun x i=>f i (x i)) z x=
      productWeight (fun i=>restrictWeight (w i) (f i) (z i)) x := by
  classical
  unfold restrictWeight productWeight
  by_cases h : ∀i,f i (x i)=z i
  · rw [if_pos (funext h)]
    simp [h]
  · have hn : (fun i=>f i (x i))≠z := fun he=>h (congrFun he)
    rw [if_neg hn]
    push_neg at h; obtain ⟨i,hi⟩:=h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

theorem condition_product {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (w : I→Weight X) (f : I→X→Y) (z : I→Y) :
    conditional (productWeight w) (fun x i=>f i (x i)) z=
      productWeight (fun i=>conditional (w i) (f i) (z i)) := by
  funext x
  rw [conditional,restrict_product,product_fiber]
  unfold productWeight conditional
  rw [Finset.prod_div_distrib]

/-- Joint suffix law after conditioning on a coordinatewise prefix is
the product of the actual local conditional pushforwards. -/
theorem conditional_push_product {I X Y Z : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (w : I→Weight X) (f : I→X→Y) (g : I→X→Z) (h : I→X) :
    pushWeight (conditional (productWeight w) (fun x i=>f i (x i)) (fun i=>f i (h i))) (fun x i=>g i (x i))=
      productWeight (fun i=>pushWeight (conditional (w i) (f i) (f i (h i))) (g i)) := by
  funext z
  rw [condition_product,product_fiber]

def tv {X : Type*} [Fintype X] (w v : Weight X) : ℝ :=
  (∑x,|w x-v x|)/2

theorem tv_nonneg {X : Type*} [Fintype X] (w v : Weight X) : 0≤tv w v :=
  div_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) (by norm_num)

theorem tv_self {X : Type*} [Fintype X] (w : Weight X) : tv w w=0 := by
  simp [tv]

/-- Appending identical independent factors preserves total variation.
This is checked directly by factoring the absolute difference and summing,
not assumed from the source's block-diagonal observation. -/
theorem tv_product_one {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (w v : I→Weight X) (hw : ∀i,Valid (w i)) (j : I)
    (he : ∀i,i≠j→w i=v i) :
    tv (productWeight w) (productWeight v)=tv (w j) (v j) := by
  let g : I→Weight X := fun i=>if i=j then fun x=>|w j x-v j x| else w i
  have H (x : I→X) : |productWeight w x-productWeight v x|=productWeight g x := by
    let a := ∏i∈(Finset.univ.erase j),w i (x i)
    have ha : 0≤a := Finset.prod_nonneg (fun i _=>(hw i).1 _)
    have hav : (∏i∈(Finset.univ.erase j),v i (x i))=a := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [←he i (Finset.mem_erase.mp hi).1]
    have hag : (∏i∈(Finset.univ.erase j),g i (x i))=a := by
      apply Finset.prod_congr rfl; intro i hi
      simp [g,(Finset.mem_erase.mp hi).1]
    have hpw : productWeight w x=a*w j (x j) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
    have hpv : productWeight v x=a*v j (x j) := by
      unfold productWeight
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j),hav]
    have hpg : productWeight g x=a*|w j (x j)-v j (x j)| := by
      unfold productWeight
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j),hag]
      simp [g]
    rw [hpw,hpv,hpg,←mul_sub,abs_mul,abs_of_nonneg ha]
  unfold tv
  simp_rw [H]
  unfold productWeight
  rw [←Fintype.prod_sum,Finset.prod_eq_single j]
  · simp [g]
  · intro i hi hne; simp [g,hne,(hw i).2]
  · simp
end
end Kontorovich
