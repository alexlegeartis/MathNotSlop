import Top
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
open scoped BigOperators
namespace Leck
noncomputable section

/-- Elementary union bound on independent zero choices, proved by multiplying
the two-factor inequality (n-a)(n-b) ≥ n(n-a-b). The scaled version also
handles empty products without division or negative powers. -/
lemma product_bound {ι : Type*} (n : ℕ) (f : ι → ℕ) (S : Finset ι)
    (hs : ∑ i ∈ S, f i ≤ n) :
    (n - ∑ i ∈ S, f i) * n^S.card ≤ n * ∏ i ∈ S, (n-f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha] at hs
    rw [sum_insert ha,card_insert_of_notMem ha,prod_insert ha,pow_succ]
    let b := ∑ i ∈ S, f i
    let c := n-(f a+b)
    have h1 : n = f a+b+c := by dsimp [c,b]; omega
    have h2 : n-f a = c+b := by omega
    have h3 : n-b = c+f a := by omega
    have h : c*n ≤ (n-f a)*(n-b) := calc
      _ = c*(f a+b+c) := congrArg (c*·) h1
      _ ≤ c*(f a+b+c)+f a*b := Nat.le_add_right _ _
      _ = (c+b)*(c+f a) := by ring
      _ = _ := by rw [← h2,← h3]
    change c*(n^S.card*n) ≤ n*((n-f a)*∏ i ∈ S, (n-f i))
    calc
      _ = (c*n)*n^S.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = (n-f a)*((n-b)*n^S.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by ring

/-- A rank-k point with a saturated coordinate has at most one support
coordinate, hence strictly more top choices than a split support of size 2. -/
lemma interior_gap {m n : ℕ} (hm : 1≤m) (hn : 4≤n) (f : Fin m→ℕ)
    (hs : ∑ i, f i≤1) :
    (n-2)*n^(m-1) < ∏ i, (n-f i) := by
  have H := product_bound n f univ (by omega)
  rw [card_univ,Fintype.card_fin] at H
  have H1 : (n-1)*n^m ≤ n*∏ i, (n-f i) :=
    (Nat.mul_le_mul_right _ (show n-1≤n-∑ i,f i by omega)).trans H
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
  calc
    _ = (n-2)*(n^(m-1)*n) := by ring
    _ = (n-2)*n^m := by rw [← pow_succ]; congr 2; omega
    _ < (n-1)*n^m := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ _ := H1

/-- In the boundary case, a saturated coordinate forces support ≤n−1.
Its top shadow strictly exceeds the concentrated two-block witness. -/
lemma boundary_gap {m n : ℕ} (hm : 2≤m) (hn : 3≤n) (f : Fin m→ℕ)
    (hs : ∑ i,f i≤n-1) :
    2*n^(m-2) < ∏ i,(n-f i) := by
  have H := product_bound n f univ (by omega)
  rw [card_univ,Fintype.card_fin] at H
  have H1 : n^m ≤ n*∏ i,(n-f i) := by
    have H2 := Nat.mul_le_mul_right (n^m) (show 1≤n-∑ i,f i by omega)
    rw [one_mul] at H2
    exact H2.trans H
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
  calc
    _ = 2*(n*n^(m-2)) := by ring
    _ < n*(n*n^(m-2)) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = n^(m-2)*n*n := by ring
    _ = n^m := by rw [← pow_succ,← pow_succ]; congr 1; omega
    _ ≤ _ := H1

#print axioms product_bound
#print axioms interior_gap
#print axioms boundary_gap
end
end Leck
