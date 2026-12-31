import Mark

namespace FHT
open Finset
noncomputable section

/-- Count final dominoes by the previous tiling and the new label. -/
theorem count_append (n : ℕ) :
    b (n+2) = ∑ t : Tiling n, (dom t.1.1 + 1) := by
  have h := (Fintype.card_congr (appendDomEquiv n)).symm
  simpa [b,Fintype.card_sigma] using h

/-- The mark is an actual monomer position, not merely a color. -/
theorem count_marked (n : ℕ) :
    R n = ∑ t : Tiling n, mon t.1.1 := by
  simp [R,Fintype.card_sigma,pos_card,mon]

/-- Count marked tilings using their unique deleted-gap preimages. -/
theorem count_gaps (n : ℕ) :
    R (n+1) = ∑ t : Tiling n, (t.1.1.length + 1) := by
  have h := (Fintype.card_congr (markEquiv n)).symm
  simpa [R,Fintype.card_sigma] using h

/-- First marked-object count: two colors of the new final domino, or a
distinguished old monomer. There are exactly n+2 choices per old tiling. -/
theorem double_count_one (n : ℕ) : 2 * b (n+2) + R n = (n+2) * a n := by
  rw [count_append, count_marked, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _t : Tiling n, (n+2) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hw : weight t.1.1 = n := t.1.2
      rw [weight_eq] at hw
      omega
    _ = _ := by simp [a, Nat.mul_comm]

/-- Second marked-object count: a distinguished monomer inserted in a gap,
or one new final domino. Again exactly n+2 choices per old tiling. -/
theorem double_count_two (n : ℕ) :
    R (n+1) + b (n+2) = (n+2) * a n := by
  rw [count_gaps, count_append, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _t : Tiling n, (n+2) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hw : weight t.1.1 = n := t.1.2
      unfold weight at hw
      omega
    _ = _ := by simp [a, Nat.mul_comm]

/-- Balanced form avoids any ambiguity about subtraction of natural numbers. -/
theorem recurrence_balanced (m : ℕ) :
    2 * a (m+3) + (m+2) * a m = 3 * a (m+2) + (m+2) * a (m+1) := by
  have h1 := double_count_one (m+1)
  have h2 := double_count_two m
  have h3 := final_count (m+2)
  have h4 := final_count (m+1)
  change 2 * b (m+3) + R (m+1) = (m+3) * a (m+1) at h1
  change a (m+3) = a (m+2) + b (m+3) at h3
  change a (m+2) = a (m+1) + b (m+2) at h4
  rw [show m+3 = (m+2)+1 by omega, Nat.add_mul, one_mul] at h1
  change 2 * b (m+3) + R (m+1) = (m+2)*a (m+1) + a (m+1) at h1
  omega

theorem tiling_recurrence (n : ℕ) (hn : 3 ≤ n) :
    2 * a n = 3 * a (n-1) + (n-1) * a (n-2) - (n-1) * a (n-3) := by
  have h := recurrence_balanced (n-3)
  rw [show n-3+3=n by omega, show n-3+2=n-1 by omega, show n-3+1=n-2 by omega] at h
  omega

def emptyShape : Shape 0 := ⟨[], rfl⟩
def emptyTiling : Tiling 0 := ⟨emptyShape, Equiv.refl _⟩

theorem shape_zero (w : Shape 0) : w = emptyShape := by
  apply Subtype.ext
  apply List.length_eq_zero_iff.mp
  have := shape_length_le w
  omega

theorem tiling_zero (t : Tiling 0) : t = emptyTiling := by
  rcases t with ⟨w,p⟩
  have h := shape_zero w
  subst w
  congr
  change p = (Equiv.refl (Fin 0))
  ext x
  exact Fin.elim0 x

instance : Unique (Tiling 0) := ⟨⟨emptyTiling⟩, tiling_zero⟩

theorem a_zero : a 0 = 1 := Fintype.card_unique

instance : IsEmpty (FinalDomino 1) := ⟨by
  intro t
  have hw : weight t.1.1.1 = 1 := t.1.1.2
  have hhead : t.1.1.1.head? = some true := t.2
  rw [eq_cons_tail hhead, weight_true] at hw
  omega⟩

theorem b_one : b 1 = 0 := Fintype.card_eq_zero

theorem a_one : a 1 = 1 := by
  have h := final_count 0
  simpa [a_zero,b_one] using h

theorem b_two : b 2 = 1 := by
  have h := count_append 0
  change b 2 = ∑ t : Tiling 0, (dom t.1.1 + 1) at h
  have hc : ∀ t : Tiling 0, dom t.1.1 + 1 = 1 := by
    intro t
    rw [tiling_zero t]
    rfl
  rw [h]
  simp [hc]

theorem a_two : a 2 = 2 := by
  have h := final_count 1
  simpa [a_one,b_two] using h

end
end FHT
