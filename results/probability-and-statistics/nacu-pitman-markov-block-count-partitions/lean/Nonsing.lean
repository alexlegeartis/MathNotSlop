import Base
import Capacity
import Normal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count
namespace EPPF
open Finset
lemma ns_sum (l : List ℕ) :
    nonsing l = ∑ i : Fin l.length, if 0 < l[i] then 1 else 0 := by
  rw [← sum_filter]; simp [nonsing]
@[simp] lemma ns_nil : nonsing [] = 0 := by simp [ns_sum]
lemma ns_cons (a : ℕ) (l : List ℕ) :
    nonsing (a::l) = (if 0 < a then 1 else 0) + nonsing l := by
  rw [ns_sum,ns_sum]
  change (∑ i : Fin (l.length+1), if 0 < (a::l)[i.val] then 1 else 0) = _
  rw [Fin.sum_univ_succ]
  by_cases h : 0 < a <;> simp [h]
lemma ns_count (l : List ℕ) :
    nonsing l = l.countP (fun a => decide (0 < a)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ns_cons, ih,List.countP_cons,Nat.add_comm]
lemma ns_append (l m : List ℕ) : nonsing (l++m) = nonsing l + nonsing m := by
  simp [ns_count,List.countP_append]
lemma ns_rep (n a : ℕ) :
    nonsing (List.replicate n a) = if 0 < a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,ns_cons,ih]
    split <;> omega
lemma ns_zero (l : List ℕ) : nonsing l = 0 ↔ l = List.replicate l.length 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a <;> simp [ns_cons,List.replicate_succ,ih]
lemma ns_total (l : List ℕ) : nonsing l = 0 ↔ total l = l.length := by
  have aux (xs : List ℕ) : nonsing xs = 0 ↔ xs.sum = 0 := by
    induction xs with
    | nil => simp
    | cons a xs ih => cases a <;> simp [ns_cons,ih]
  simp [total,aux]
lemma ns_normal (l : List ℕ) (h : nonsing l ≤ 1) : l.Perm (normal l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    rw [ns_cons] at h
    cases a with
    | succ a =>
      have hz : nonsing l = 0 := by simp at h; omega
      have hs := (ns_total l).mp hz
      unfold total at hs
      have e : l.sum = 0 := by omega
      simp only [normal,List.cons_ne_nil,if_false,List.sum_cons,e,Nat.add_zero,
        List.length_cons,Nat.add_sub_cancel]
      exact List.Perm.cons _ (List.Perm.of_eq ((ns_zero l).mp hz))
    | zero =>
      have p := ih (by simpa using h)
      cases l with
      | nil => simp [normal]
      | cons b xs =>
        simp [normal,List.replicate_succ] at p ⊢
        exact (p.cons 0).trans (List.Perm.swap _ _ _)
end EPPF
