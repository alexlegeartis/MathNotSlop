import Placement
import Weight
namespace WQ
open Finset
noncomputable section
def W (q : ℝ) (s a b c : ℕ) : ℝ :=
  ∑ p ∈ placements s (a+b) b c, wt q p

lemma W_zero (q : ℝ) (s : ℕ) : W q s 0 0 0 = 1 := by
  simp [W,placement_zero,wt,cost]

lemma open_sum (q : ℝ) (s a b c : ℕ) :
    ∑ p ∈ openSet s a b c, wt q p = if 0<a then W q s (a-1) b c else 0 := by
  by_cases ha : 0<a
  · simp only [openSet,ha,if_true,W]
    rw [show a+b-1=a-1+b by omega]
  · simp [openSet,ha]

lemma new_sum {q : ℝ} (hu : q<1) (s a b c : ℕ) :
    ∑ p ∈ newSet s a b c, wt q p =
      if 0<b then (q^(a+(s-c))*qnum q (a+1))*W q s (a+1) (b-1) c else 0 := by
  by_cases hb : 0<b
  · simp only [newSet,hb,if_true,sum_addRow,W]
    rw [show a+1+(b-1)=a+b by omega, mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hg,hnb,hoc⟩ := placements_iff.mp hp
    exact new_row hu hb (by simpa [Nat.add_assoc] using hg) hnb hoc
  · simp [newSet,hb]

lemma old_sum {q : ℝ} (hu : q<1) (s a b c : ℕ) (hcs : c≤s) :
    ∑ p ∈ oldSet s a b c, wt q p =
      if 0<c then (q^(2*a+(s-c))*qnum q (s-c+1))*W q s a b (c-1) else 0 := by
  by_cases hc : 0<c
  · simp only [oldSet,hc,if_true,sum_addRow,W,mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hg,hnb,hoc⟩ := placements_iff.mp hp
    exact old_row hu hc hcs (by simpa [Nat.add_assoc] using hg) hnb hoc
  · simp [oldSet,hc]

lemma W_rec {q : ℝ} (hu : q<1) (s a b c : ℕ) (hcs : c≤s) (hN : 0<a+2*b+c) :
    W q s a b c =
      (if 0<a then W q s (a-1) b c else 0) +
      (if 0<c then (q^(2*a+(s-c))*qnum q (s-c+1))*W q s a b (c-1) else 0) +
      (if 0<b then (q^(a+(s-c))*qnum q (a+1))*W q s (a+1) (b-1) c else 0) := by
  conv_lhs => unfold W
  rw [decomposition hN,
    sum_union ((disjoint_union_left).mpr ⟨open_disjoint_new s a b c,old_disjoint_new s a b c⟩),
    sum_union (open_disjoint_old s a b c),open_sum,old_sum hu s a b c hcs,new_sum hu]
end
end WQ
