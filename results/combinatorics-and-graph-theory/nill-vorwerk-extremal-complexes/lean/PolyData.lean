import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

namespace NV

open Polynomial Finset

/-- All polynomials of degree at most k, with the zero polynomial included. -/
noncomputable abbrev P (K : Type*) [Field K] (k : ℕ) := Polynomial.degreeLT K (k+1)

variable {K : Type*} [Field K] {n k : ℕ}

lemma bounded (f : P K k) : (f : K[X]).natDegree ≤ k := by
  have h := f.property
  change (f : K[X]) ∈ degreeLT K (k+1) at h
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at h
  exact h

lemma mem_bound (f : K[X]) (h : f.natDegree ≤ k) : f ∈ P K k := by
  change f ∈ degreeLT K (k+1)
  rwa [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]

noncomputable instance polyFintype [Fintype K] (k : ℕ) : Fintype (P K k) := by
  classical
  exact Fintype.ofEquiv (Fin (k+1) → K) (degreeLTEquiv K (k+1)).toEquiv.symm

lemma polyCard [Fintype K] (k : ℕ) : Fintype.card (P K k) = (Fintype.card K) ^ (k+1) := by
  classical
  rw [Fintype.card_congr (degreeLTEquiv K (k+1)).toEquiv, Fintype.card_fun, Fintype.card_fin]

noncomputable def const (k : ℕ) (y : K) : P K k :=
  ⟨C y, mem_bound _ (by simp)⟩

@[simp] lemma eval_const (k : ℕ) (x y : K) : ((const k y : P K k) : K[X]).eval x = y := by
  simp [const]

/-- The selected-coordinate vanishing polynomial, including the empty product. -/
noncomputable def vanishing (a : Fin n ↪ K) (I : Finset (Fin n)) : K[X] :=
  ∏ i ∈ I, (X - C (a i))

lemma vanishing_ne_zero (a : Fin n ↪ K) (I : Finset (Fin n)) : vanishing a I ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (a i))

lemma vanishing_bound (a : Fin n ↪ K) (I : Finset (Fin n)) : (vanishing a I).natDegree ≤ I.card := by
  classical
  unfold vanishing
  calc
   _ ≤ ∑ i ∈ I, (X - C (a i)).natDegree := natDegree_prod_le _ _
   _ = I.card := by simp

lemma vanishing_eval_zero_iff (a : Fin n ↪ K) (I : Finset (Fin n)) (j : Fin n) :
    (vanishing a I).eval (a j) = 0 ↔ j ∈ I := by
  classical
  simp only [vanishing, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨i, hi, hji⟩
    exact (a.injective hji).symm ▸ hi
  · intro hj
    exact ⟨j, hj, rfl⟩

/-- Add the selected-coordinate vanishing polynomial to a bounded polynomial. -/
noncomputable def change (a : Fin n ↪ K) (f : P K k) (I : Finset (Fin n))
    (hI : I.card = k) : P K k :=
  ⟨f.val + vanishing a I, mem_bound _ (natDegree_add_le_of_degree_le (bounded f)
      (hI ▸ vanishing_bound a I))⟩

lemma change_ne (a : Fin n ↪ K) (f : P K k) (I : Finset (Fin n)) (hI : I.card = k) :
    change a f I hI ≠ f := by
  intro h
  have hh := congrArg Subtype.val h
  change f.val + vanishing a I = f.val at hh
  exact vanishing_ne_zero a I (add_left_cancel (hh.trans (add_zero f.val).symm))

lemma eval_change_iff (a : Fin n ↪ K) (f : P K k) (I : Finset (Fin n))
    (hI : I.card = k) (j : Fin n) :
    (f : K[X]).eval (a j) = ((change a f I hI : P K k) : K[X]).eval (a j) ↔ j ∈ I := by
  change f.val.eval (a j) = (f.val + vanishing a I).eval (a j) ↔ j ∈ I
  rw [eval_add, ← vanishing_eval_zero_iff a I j]
  constructor
  · intro h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  · intro h
    rw [h, add_zero]

end NV
