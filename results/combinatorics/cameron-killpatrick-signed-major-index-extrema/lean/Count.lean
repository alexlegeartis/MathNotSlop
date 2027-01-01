import Core
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

namespace SignedExtrema

open scoped BigOperators
open Classical
noncomputable section
attribute [local instance] Classical.propDecidable
abbrev History (m n : ℕ) := Fin n → Choice m

def historyWeight {m n : ℕ} (h : History m n) : ℕ := ∑ i, (h i).2.val

@[simp] theorem weight_cons {m n : ℕ} (a : Choice m) (h : History m n) :
    historyWeight (Fin.cons a h) = a.2.val + historyWeight h := by
  simp [historyWeight,Fin.sum_univ_succ]

@[simp] theorem ofFn_cons {m n : ℕ} (a : Choice m) (h : History m n) :
    List.ofFn (Fin.cons a h) = a :: List.ofFn h := by
  rw [List.ofFn_succ]
  simp

theorem sum_cons {A R : Type*} [Fintype A] [AddCommMonoid R] {n : ℕ}
    (f : (Fin (n+1) → A) → R) :
    (∑ h, f h) = ∑ a : A, ∑ h : Fin n → A, f (Fin.cons a h) := by
  classical
  calc
    _ = ∑ p : A × (Fin n → A), f (Fin.cons p.1 p.2) :=
      (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)) f).symm
    _ = _ := Fintype.sum_prod_type _

noncomputable def table {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (m : ℕ) (q : R) : (n : ℕ) → State S m → R
  | 0, t => if t = emptyState S m then 1 else 0
  | n+1, t => by
    classical
    exact ∑ s : State S m, ∑ a : Choice m,
      if admissible s a ∧ nextState s a = t then q ^ a.2.val * table S m q n s else 0

noncomputable def exactTable {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (m n : ℕ) (q : R) (t : State S m) : R := by
  classical
  exact ∑ h : History m n,
    if good S (List.ofFn h) ∧ stateOf S (List.ofFn h) = t then q ^ historyWeight h else 0

theorem table_eq {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (m n : ℕ) (q : R) (t : State S m) : table S m q n t = exactTable S m n q t := by
  classical
  induction n generalizing t with
  | zero =>
    rw [table, exactTable]
    simp [good,historyWeight,eq_comm]
  | succ n ih =>
    rw [table,exactTable,sum_cons]
    simp_rw [ih,exactTable]
    calc
      _ = ∑ s : State S m, ∑ a : Choice m, ∑ h : History m n,
          if (admissible s a ∧ nextState s a = t) ∧
            (good S (List.ofFn h) ∧ stateOf S (List.ofFn h) = s)
          then q ^ a.2.val * q ^ historyWeight h else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro a ha
        by_cases H : admissible s a ∧ nextState s a = t
        · simp only [H,if_true,true_and,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h hh
          split_ifs <;> simp
        · simp [H]
      _ = ∑ a : Choice m, ∑ h : History m n, ∑ s : State S m,
          if (admissible s a ∧ nextState s a = t) ∧
            (good S (List.ofFn h) ∧ stateOf S (List.ofFn h) = s)
          then q ^ a.2.val * q ^ historyWeight h else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro h hh
        rw [Finset.sum_eq_single (stateOf S (List.ofFn h))]
        · simp [ofFn_cons,good_cons_iff,weight_cons,pow_add,and_assoc,and_left_comm,and_comm]
        · intro s hs hn
          simp [Ne.symm hn]
        · simp

noncomputable def A {R : Type*} [CommSemiring R] (S : Finset Pattern) (m n : ℕ) (q : R) : R :=
  ∑ s, table S m q n s

theorem A_exact {R : Type*} [CommSemiring R] (S : Finset Pattern) (m n : ℕ) (q : R) :
    A S m n q = ∑ h : History m n,
      if good S (List.ofFn h) then q ^ historyWeight h else 0 := by
  classical
  unfold A
  simp_rw [table_eq,exactTable]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_eq_single (stateOf S (List.ofFn h))]
  · simp
  · intro s hs hn
    simp [Ne.symm hn]
  · simp

theorem historyWeight_le {m n : ℕ} (h : History m n) : historyWeight h ≤ n*m := by
  unfold historyWeight
  calc
    _ ≤ ∑ _ : Fin n, m := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (h i).2.isLt
    _ = n*m := by simp

theorem good_iff {m n : ℕ} (S : Finset Pattern) (h : History m n) :
    good S (List.ofFn h) ↔
      (∀ i, allowedHeight (h i)) ∧ ∀ i j : Fin n, i < j → pairGood S (h j) (h i) := by
  induction n with
  | zero =>
    simp [good,List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ,good,ih]
    constructor
    · rintro ⟨⟨ha,hp⟩,h0,hl⟩
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => exact h0
        | succ i => exact ha i
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (lt_irrefl _ hij).elim
          | succ j => exact hl _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
        | succ i =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij).elim
          | succ j => exact hp i j (by simpa using hij)
    · rintro ⟨ha,hp⟩
      refine ⟨⟨fun i => ha i.succ,fun i j hij => hp i.succ j.succ (by simpa using hij)⟩,ha 0,?_⟩
      intro b hb
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      exact hp 0 j.succ (Fin.succ_pos _)

#print axioms table_eq
#print axioms A_exact
#print axioms good_iff
end
end SignedExtrema
