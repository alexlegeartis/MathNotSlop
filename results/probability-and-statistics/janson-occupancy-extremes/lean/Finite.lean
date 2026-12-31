import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open scoped BigOperators
open Finset Function
namespace Janson
noncomputable section

abbrev Row (n M : ℕ) := Fin n → Fin (M+1)
def total {n M : ℕ} (x : Row n M) : ℕ := ∑ i, (x i).val
def wt {n M : ℕ} (w : ℕ→ℝ) (x : Row n M) : ℝ := ∏ i, w (x i).val
def rows (n M s : ℕ) : Finset (Row n M) := univ.filter (fun x => total x=s)
def Z (w : ℕ→ℝ) (n M s : ℕ) : ℝ := ∑ x ∈ rows n M s, wt w x
def countVal {n M : ℕ} (x : Row n M) (a : Fin (M+1)) : ℕ := (univ.filter (fun i => x i=a)).card
def marked (n M s : ℕ) (a : Fin (M+1)) : Finset (Row n M × Fin n) :=
  ((rows n M s).product univ).filter (fun z => z.1 z.2=a)

theorem wt_nonneg (w : ℕ→ℝ) (hw : ∀ k,0≤w k) {n M : ℕ} (x : Row n M) : 0≤wt w x :=
  prod_nonneg (fun _ _ => hw _)
theorem Z_nonneg (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (n M s : ℕ) : 0≤Z w n M s :=
  sum_nonneg (fun _ _ => wt_nonneg w hw _)

theorem total_update {n M : ℕ} (x : Row n M) (i : Fin n) (a : Fin (M+1)) :
    total (update x i a)+(x i).val=total x+a.val := by
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (mem_univ i)]
  have H : ∑ j ∈ univ.erase i, ((update x i a) j).val = ∑ j ∈ univ.erase i,(x j).val := by
    apply sum_congr rfl
    intro j hj
    rw [update_of_ne (ne_of_mem_erase hj)]
  rw [H,update_self]
  omega

theorem wt_update {n M : ℕ} (w : ℕ→ℝ) (x : Row n M) (i : Fin n) (a : Fin (M+1)) :
    wt w (update x i a)*w (x i).val=wt w x*w a.val := by
  unfold wt
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ _ (mem_univ i)]
  have H : ∏ j ∈ univ.erase i,w ((update x i a) j).val = ∏ j ∈ univ.erase i,w (x j).val := by
    apply prod_congr rfl
    intro j hj
    rw [update_of_ne (ne_of_mem_erase hj)]
  rw [H,update_self]
  ring

theorem nonzero_count_le_total {n M : ℕ} (x : Row n M) :
    (univ.filter (fun i => x i≠0)).card ≤ total x := by
  unfold total
  calc
    _ = ∑ i : Fin n, if x i≠0 then 1 else 0 := by
      rw [card_eq_sum_ones,sum_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases h : x i≠0
      · rw [if_pos h]
        have : (x i).val ≠ 0 := fun h0 => h (Fin.ext h0)
        omega
      · rw [if_neg h]
        exact Nat.zero_le _

theorem zeros_ge {n M : ℕ} (x : Row n M) (s : ℕ) (hs : total x=s) :
    n ≤ countVal x 0+s := by
  have H := nonzero_count_le_total x
  have E := card_filter_add_card_filter_not (s:= (univ : Finset (Fin n))) (fun i => x i=0)
  rw [hs] at H
  simp only [Fintype.card_fin,card_univ] at E
  unfold countVal
  have E' : (univ.filter (fun i : Fin n => x i = 0)).card + (univ.filter (fun i : Fin n => x i ≠ 0)).card = n := E
  omega

theorem positives_le {n M : ℕ} (x : Row n M) (a : Fin (M+1)) (ha : a≠0) :
    countVal x a ≤ total x := by
  unfold countVal
  apply le_trans (card_le_card ?_) (nonzero_count_le_total x)
  intro i hi
  simp only [mem_filter,mem_univ,true_and] at hi ⊢
  exact fun H => ha (hi.symm.trans H)

theorem marked_sum {n M s : ℕ} (w : ℕ→ℝ) (a : Fin (M+1)) :
    (∑ z ∈ marked n M s a, wt w z.1) = ∑ x ∈ rows n M s, (countVal x a:ℝ)*wt w x := by
  unfold marked
  rw [sum_filter]
  change (∑ z ∈ (rows n M s) ×ˢ (univ : Finset (Fin n)), if z.1 z.2=a then wt w z.1 else 0) = _
  rw [sum_product]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter]
  simp [countVal,nsmul_eq_mul]

theorem mem_marked {n M s : ℕ} (a : Fin (M+1)) (z : Row n M × Fin n) :
    z ∈ marked n M s a ↔ total z.1=s ∧ z.1 z.2=a := by
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp (mem_product.mp h1).1).2,h2⟩
  · rintro ⟨h1,h2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,mem_univ _⟩,h2⟩

theorem mark_update_bij {n M s : ℕ} (a : Fin (M+1)) (w : ℕ→ℝ) :
    (∑ z ∈ marked n M (s+a.val) a, wt w z.1*w 0) =
      ∑ z ∈ marked n M s 0, wt w z.1*w a.val := by
  symm
  apply sum_bij (fun z _ => (update z.1 z.2 a,z.2))
  · intro z hz
    rw [mem_marked] at hz ⊢
    have H := total_update z.1 z.2 a
    rw [hz.1,hz.2] at H
    exact ⟨by simpa using H,by simp⟩
  · intro z hz z' hz' h
    have hi0 := congrArg (fun z : Row n M × Fin n => z.2) h
    have hi : z.2=z'.2 := hi0
    rw [mem_marked] at hz hz'
    apply Prod.ext _ hi
    have he := congrArg (fun z : Row n M × Fin n => z.1) h
    funext j
    by_cases hj : j=z.2
    · rw [hj,hz.2,hi,hz'.2]
    · have hj' : j≠z'.2 := by simpa [←hi] using hj
      simpa [update_of_ne hj,update_of_ne hj'] using congrFun he j
  · intro z hz
    rw [mem_marked] at hz
    refine ⟨(update z.1 z.2 0,z.2),?_,?_⟩
    · rw [mem_marked]
      refine ⟨?_,by simp⟩
      have H := total_update z.1 z.2 (0 : Fin (M+1))
      rw [hz.1,hz.2] at H
      simp at H
      omega
    · change (update (update z.1 z.2 0) z.2 a,z.2)=z
      apply Prod.ext
      · funext j
        by_cases hj : j=z.2
        · change (update (update z.1 z.2 0) z.2 a) j=z.1 j
          rw [hj,update_self,hz.2]
        · simp [update_of_ne hj]
      · rfl
  · intro z hz
    rw [mem_marked] at hz
    have H := wt_update w z.1 z.2 a
    rw [hz.2] at H
    exact H.symm

theorem recurrence {n M s : ℕ} (a : Fin (M+1)) (ha : a≠0)
    (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (hs : s+a.val≤M) :
    ((n:ℝ)-(M:ℝ))*Z w n M s*w a.val ≤ (M:ℝ)*Z w n M (s+a.val)*w 0 := by
  have H := mark_update_bij (n:=n) (s:=s) a w
  simp_rw [← sum_mul,marked_sum] at H
  have L : ((n:ℝ)-(M:ℝ))*Z w n M s ≤ ∑ x ∈ rows n M s, (countVal x 0:ℝ)*wt w x := by
    unfold Z
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (wt_nonneg w hw x)
    have ht : total x=s := (mem_filter.mp hx).2
    have H := zeros_ge x s ht
    have Hr : (n:ℝ)≤countVal x 0+(s:ℝ) := by exact_mod_cast H
    have hs' : (s:ℝ)≤M := by exact_mod_cast (show s≤M by omega)
    linarith
  have R : (∑ x ∈ rows n M (s+a.val), (countVal x a:ℝ)*wt w x) ≤ (M:ℝ)*Z w n M (s+a.val) := by
    unfold Z
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (wt_nonneg w hw x)
    have ht : total x=s+a.val := (mem_filter.mp hx).2
    exact_mod_cast ((positives_le x a ha).trans (ht ▸ hs))
  calc
    _ ≤ _ * w a.val := mul_le_mul_of_nonneg_right L (hw _)
    _ = _ := H.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right R (hw 0)
end
end Janson

