import Deficits
import Mathlib.Data.Finset.Prod

open scoped BigOperators
set_option linter.unusedSectionVars false
namespace SchneiderThree
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem oneThree_inj : Function.Injective (oneThree : ι → ι → ℕ) := by
  intro i j h
  have hh := congrFun h i
  by_contra H
  simp [oneThree,H] at hh

theorem twoOne_inj {i k a b : ι} (h : twoOne i k = twoOne a b)
    (hik : i ≠ k) (hab : a ≠ b) : i = a ∧ k = b := by
  have hh := congrFun h i
  have hi : i = a := by
    by_contra H
    by_cases J : i = b <;> simp_all [twoOne]
  subst a
  refine ⟨rfl, ?_⟩
  have hh := congrFun h k
  by_contra H
  simp [twoOne,hik.symm,H] at hh

theorem allOne_inj : Function.Injective (allOne : Finset ι → ι → ℕ) := by
  intro s t h
  ext i
  have hh := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [allOne]

theorem oneTwo_ne (i a b : ι) : oneThree i ≠ twoOne a b := by
  intro h
  have hh := congrFun h i
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [oneThree,twoOne]

theorem oneAll_ne (i : ι) (s : Finset ι) : oneThree i ≠ allOne s := by
  intro h
  have hh := congrFun h i
  by_cases hi : i ∈ s <;> simp [oneThree,allOne,hi] at hh

theorem twoAll_ne (i k : ι) (s : Finset ι) : twoOne i k ≠ allOne s := by
  intro h
  have hh := congrFun h i
  by_cases hi : i ∈ s <;> simp [twoOne,allOne,hi] at hh

theorem oneThree_sum (i : ι) : ∑ j, oneThree i j = 3 := by
  simp [oneThree]

theorem twoOne_sum (i k : ι) (hik : i ≠ k) : ∑ j, twoOne i k j = 3 := by
  have he (j : ι) : twoOne i k j = (if j = i then 2 else 0) + (if j = k then 1 else 0) := by
    by_cases hi : j = i
    · simp [twoOne,hi,hik]
    · simp [twoOne,hi]
  simp [he,Finset.sum_add_distrib]

theorem allOne_sum (s : Finset ι) : ∑ j, allOne s j = s.card := by
  classical
  calc
    _ = ∑ j ∈ s, (1 : ℕ) := by simp [allOne]
    _ = _ := by simp

#print axioms twoOne_inj
#print axioms allOne_sum

def D1 (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ℕ) :=
  Finset.univ.image oneThree
def D2 (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ℕ) :=
  Finset.univ.offDiag.image fun p : ι × ι => twoOne p.1 p.2
def D3 (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ℕ) :=
  (Finset.univ.powersetCard 3).image allOne
def totalDeficits (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ℕ) :=
  (D1 ι ∪ D2 ι) ∪ D3 ι

theorem mem_total (d : ι → ℕ) : d ∈ totalDeficits ι ↔ ∑ j, d j = 3 := by
  constructor
  · intro hd
    simp only [totalDeficits, D1, D2, D3, Finset.mem_union, Finset.mem_image] at hd
    rcases hd with (⟨i, -, rfl⟩ | ⟨⟨i,k⟩, hh, rfl⟩) | ⟨s, hh, rfl⟩
    · exact oneThree_sum _
    · exact twoOne_sum _ _ (Finset.mem_offDiag.mp hh).2.2
    · rw [allOne_sum]
      exact (Finset.mem_powersetCard.mp hh).2
  · intro h
    rcases deficits_cases d h with ⟨i,rfl⟩ | ⟨i,k,hi,rfl⟩ | ⟨s,hs,rfl⟩
    · simp [totalDeficits,D1]
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(i,k),by simp [hi],rfl⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨s,by simp [Finset.mem_powersetCard,hs],rfl⟩

theorem sum_deficits (f : (ι → ℕ) → ℝ) (A B C : ℝ)
    (hA : ∀ i, f (oneThree i) = A)
    (hB : ∀ i k, i ≠ k → f (twoOne i k) = B)
    (hC : ∀ s : Finset ι, s.card = 3 → f (allOne s) = C) :
    ∑ d ∈ totalDeficits ι, f d =
      Fintype.card ι * A + ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) * B +
        ((Fintype.card ι).choose 3 : ℝ) * C := by
  have hd12 : Disjoint (D1 ι) (D2 ι) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hi hk
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨a,b⟩,-,he⟩ := Finset.mem_image.mp hk
    exact oneTwo_ne i a b he.symm
  have hd123 : Disjoint (D1 ι ∪ D2 ι) (D3 ι) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hi hk
    obtain ⟨s,-,rfl⟩ := Finset.mem_image.mp hk
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨i,-,he⟩ := Finset.mem_image.mp hi
      exact oneAll_ne i s he
    · obtain ⟨⟨a,b⟩,-,he⟩ := Finset.mem_image.mp hi
      exact twoAll_ne a b s he
  have hs1 : ∑ d ∈ D1 ι, f d = Fintype.card ι * A := by
    unfold D1
    rw [Finset.sum_image (fun _ _ _ _ h => oneThree_inj h)]
    simp [hA]
  have hs2 : ∑ d ∈ D2 ι, f d = ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) * B := by
    unfold D2
    rw [Finset.sum_image]
    · rw [Finset.sum_congr rfl (fun p hp => hB p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)]
      simp [Nat.mul_sub_left_distrib]
    · intro p hp q hq h
      exact Prod.ext (twoOne_inj h (Finset.mem_offDiag.mp hp).2.2 (Finset.mem_offDiag.mp hq).2.2).1
        (twoOne_inj h (Finset.mem_offDiag.mp hp).2.2 (Finset.mem_offDiag.mp hq).2.2).2
  have hs3 : ∑ d ∈ D3 ι, f d = ((Fintype.card ι).choose 3 : ℝ) * C := by
    unfold D3
    rw [Finset.sum_image (fun _ _ _ _ h => allOne_inj h)]
    rw [Finset.sum_congr rfl (fun s hs => hC s (Finset.mem_powersetCard.mp hs).2)]
    simp [Finset.card_powersetCard]
  rw [totalDeficits, Finset.sum_union hd123, Finset.sum_union hd12, hs1,hs2,hs3]

#print axioms sum_deficits
end SchneiderThree
