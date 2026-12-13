import BarrierCollision
open scoped BigOperators
namespace OSP.Erdos413

open scoped Classical in
theorem pair_collision_mass {I P : Type*} [Fintype I] [Fintype P]
    (w : P → ℝ) (hw : ∑ p, w p = 1) (i j : I) (hij : i ≠ j) :
    (∑ a : I → P, if a i = a j then ∏ k, w (a k) else 0) = ∑ p, w p^2 := by
  classical
  calc
    _ = ∑ a : I → P, ∑ p : P, if a i = p ∧ a j = p then ∏ k, w (a k) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a i = a j
      · simp [← h]
      · rw [if_neg h, Finset.sum_eq_zero]
        exact fun p _ => if_neg (fun hp => h (hp.1.trans hp.2.symm))
    _ = ∑ p : P, ∑ a : I → P, if a i = p ∧ a j = p then ∏ k, w (a k) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun p _ => pinned_two_mass w hw i j hij p

open scoped Classical in
theorem injective_draw_mass {I P : Type*} [Fintype I] [Fintype P]
    (w : P → ℝ) (hw : ∑ p, w p = 1) (hn : ∀ p, 0 ≤ w p) :
    1 - (Fintype.card I : ℝ)^2 * (∑ p, w p ^ 2) ≤
      ∑ a : I → P, if Function.Injective a then ∏ k, w (a k) else 0 := by
  classical
  let W (a : I → P) := ∏ k, w (a k)
  let A (a : I → P) := if Function.Injective a then W a else 0
  let C (a : I → P) (i j : I) := if i ≠ j ∧ a i = a j then W a else 0
  have hnC (a : I → P) (i j : I) : 0 ≤ C a i j := by
    unfold C
    split
    · exact Finset.prod_nonneg fun k _ => hn (a k)
    · exact le_rfl
  have hpt (a : I → P) : W a ≤ A a + ∑ i : I, ∑ j : I, C a i j := by
    by_cases h : Function.Injective a
    · simpa [A,h] using Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnC a i j))
    · simp only [Function.Injective, not_forall, _root_.not_imp] at h
      obtain ⟨i,j,hij,hnij⟩ := h
      have hh := (Finset.single_le_sum (f := C a i)
          (fun j _ => hnC a i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j : I, C a i j)
          (fun i _ => Finset.sum_nonneg (fun j _ => hnC a i j)) (Finset.mem_univ i))
      simpa [A, C, hij, hnij, show ¬Function.Injective a from fun h => hnij (h hij)] using hh
  have hW : ∑ a : I → P, W a = 1 := by
    change (∑ a : I → P, ∏ k, w (a k)) = 1
    rw [← Fintype.prod_sum]
    simp [hw]
  have hC (i j : I) : (∑ a : I → P, C a i j) ≤ ∑ p, w p^2 := by
    by_cases h : i = j
    · simpa [C,h] using Finset.sum_nonneg (fun p (_ : p ∈ Finset.univ) => sq_nonneg (w p))
    · simpa [C,h,W] using (pair_collision_mass w hw i j h).le
  have hsum : (∑ a : I → P, ∑ i : I, ∑ j : I, C a i j) ≤
      (Fintype.card I : ℝ)^2*(∑ p, w p^2) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : I, ∑ j : I, ∑ a : I → P, C a i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ ∑ i : I, ∑ j : I, ∑ p : P, w p^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hC i j
      _ = _ := by simp [pow_two, mul_assoc]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpt a)
  rw [hW, Finset.sum_add_distrib] at H
  exact sub_le_iff_le_add.mpr (H.trans (add_le_add_right hsum _))

#print axioms injective_draw_mass
end OSP.Erdos413
