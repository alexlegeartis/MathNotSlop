import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Finset
open scoped BigOperators
namespace Pickands

abbrev Sample (n:ℕ) := Fin n → ℝ

def pairSum (n:ℕ) (f:Fin n→Fin n→ℝ):ℝ :=
  ∑ i:Fin n,∑ j:Fin n,if i<j then f i j else 0

def tripleSum (n:ℕ) (f:Fin n→Fin n→Fin n→ℝ):ℝ :=
  ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<k then f i j k else 0

def allPair (n:ℕ) (f:Fin n→Fin n→ℝ):ℝ :=
  ∑ i:Fin n,∑ j:Fin n,if i≠j then f i j else 0

def allTriple (n:ℕ) (f:Fin n→Fin n→Fin n→ℝ):ℝ :=
  ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i≠j ∧ i≠k ∧ j≠k then f i j k else 0

lemma pair_point {n:ℕ} (f:Fin n→Fin n→ℝ) (hs:∀ i j,f i j=f j i) (i j:Fin n):
    (if i≠j then f i j else 0)=
    (if i<j then f i j else 0)+(if j<i then f j i else 0) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij,hij.ne,hij.not_gt]
  · simp
  · simp [hji,hji.ne',hji.not_gt,hs i j]

theorem allPair_eq {n:ℕ} (f:Fin n→Fin n→ℝ) (hs:∀ i j,f i j=f j i):
    allPair n f=2*pairSum n f:=by
  unfold allPair pairSum
  simp_rw [pair_point f hs,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j:Fin n=>if j<i then f j i else 0)]
  ring

lemma triple_perm (n:ℕ) (f:Fin n→Fin n→Fin n→ℝ)
    (h12:∀ i j k,f i j k=f j i k) (h23:∀ i j k,f i j k=f i k j) (i j k:Fin n):
    (f i k j=f i j k) ∧ (f j i k=f i j k) ∧ (f j k i=f i j k) ∧
    (f k i j=f i j k) ∧ (f k j i=f i j k):=by
  exact ⟨(h23 i j k).symm,(h12 i j k).symm,(h23 j k i).trans (h12 j i k),
    (h12 k i j).trans (h23 i k j),(h12 k j i).trans ((h23 j k i).trans (h12 j i k))⟩

lemma triple_point {n:ℕ} (f:Fin n→Fin n→Fin n→ℝ)
    (h12:∀ i j k,f i j k=f j i k) (h23:∀ i j k,f i j k=f i k j)
    (i j k:Fin n):
    (if i≠j ∧ i≠k ∧ j≠k then f i j k else 0)=
      (if i<j ∧ j<k then f i j k else 0)+
      (if i<k ∧ k<j then f i k j else 0)+
      (if j<i ∧ i<k then f j i k else 0)+
      (if j<k ∧ k<i then f j k i else 0)+
      (if k<i ∧ i<j then f k i j else 0)+
      (if k<j ∧ j<i then f k j i else 0):=by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=triple_perm n f h12 h23 i j k
  rw [h₁,h₂,h₃,h₄,h₅]
  split_ifs
  all_goals first | (simp only [zero_add, add_zero]; done) | (exfalso; omega)

theorem allTriple_eq {n:ℕ} (f:Fin n→Fin n→Fin n→ℝ)
    (h12:∀ i j k,f i j k=f j i k) (h23:∀ i j k,f i j k=f i k j):
    allTriple n f=6*tripleSum n f:=by
  unfold allTriple tripleSum
  simp_rw [triple_point f h12 h23,Finset.sum_add_distrib]
  have hbase : (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i<k ∧ k<j then f i k j else 0)=
      ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<k then f i j k else 0 :=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  have h₂ : (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if j<i ∧ i<k then f j i k else 0)=
      ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<k then f i j k else 0 :=by
    rw [Finset.sum_comm]
  have h₃ : (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if j<k ∧ k<i then f j k i else 0)=
      ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<k then f i j k else 0 :=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
  have h₄ : (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if k<i ∧ i<j then f k i j else 0)=
      ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<k then f i j k else 0 :=by
    calc
      _ = ∑ i:Fin n,∑ k:Fin n,∑ j:Fin n,if k<i ∧ i<j then f k i j else 0:=by
        apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_comm]
      _ = _:=by rw [Finset.sum_comm]
  have h₅ : (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if k<j ∧ j<i then f k j i else 0)=
      ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<k then f i j k else 0 :=by
    calc
      _ = ∑ i:Fin n,∑ k:Fin n,∑ j:Fin n,if k<j ∧ j<i then f k j i else 0 :=by
        apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_comm]
      _ = ∑ k:Fin n,∑ i:Fin n,∑ j:Fin n,if k<j ∧ j<i then f k j i else 0 :=by rw [Finset.sum_comm]
      _ = _ := by apply Finset.sum_congr rfl; intro k hk; rw [Finset.sum_comm]
  rw [hbase,h₂,h₃,h₄,h₅]
  ring

lemma sum_fin_reindex {n:ℕ} (e:Equiv.Perm (Fin n)) (f:Fin n→ℝ) :
    (∑ i:Fin n,f (e i))=∑ i:Fin n,f i:= Fintype.sum_equiv e _ _ (fun _=>rfl)

lemma allPair_perm {n:ℕ} (f:Fin n→Fin n→ℝ) (e:Equiv.Perm (Fin n)):
    allPair n (fun i j=>f (e i) (e j))=allPair n f:=by
  unfold allPair
  calc
    _ = ∑ i:Fin n,∑ j:Fin n,if e i≠e j then f (e i) (e j) else 0:=by
      simp only [ne_eq,e.injective.eq_iff]
    _ = ∑ i:Fin n,∑ j:Fin n,if e i≠j then f (e i) j else 0:=by
      apply Finset.sum_congr rfl; intro i hi; exact sum_fin_reindex e (fun j=>if e i≠j then f (e i) j else 0)
    _ = _:=sum_fin_reindex e (fun i=>∑ j:Fin n,if i≠j then f i j else 0)

lemma allTriple_perm {n:ℕ} (f:Fin n→Fin n→Fin n→ℝ) (e:Equiv.Perm (Fin n)):
    allTriple n (fun i j k=>f (e i) (e j) (e k))=allTriple n f:=by
  unfold allTriple
  calc
    _ = ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if e i≠e j ∧ e i≠e k ∧ e j≠e k then f (e i) (e j) (e k) else 0:=by
      simp only [ne_eq,e.injective.eq_iff]
    _ = ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if e i≠e j ∧ e i≠k ∧ e j≠k then f (e i) (e j) k else 0:=by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj; exact sum_fin_reindex e (fun k=>if e i≠e j ∧ e i≠k ∧ e j≠k then f (e i) (e j) k else 0)
    _ = ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if e i≠j ∧ e i≠k ∧ j≠k then f (e i) j k else 0:=by
      apply Finset.sum_congr rfl; intro i hi; exact sum_fin_reindex e (fun j=>∑ k:Fin n,if e i≠j ∧ e i≠k ∧ j≠k then f (e i) j k else 0)
    _ = _:=sum_fin_reindex e (fun i=>∑ j:Fin n,∑ k:Fin n,if i≠j ∧ i≠k ∧ j≠k then f i j k else 0)

theorem pairSum_perm {n:ℕ} (f:Fin n→Fin n→ℝ) (hs:∀ i j,f i j=f j i)
    (e:Equiv.Perm (Fin n)):
    pairSum n (fun i j=>f (e i) (e j))=pairSum n f:=by
  have he:=allPair_perm f e
  rw [allPair_eq _ (fun i j=>hs (e i) (e j)),allPair_eq f hs] at he
  linarith

theorem tripleSum_perm {n:ℕ} (f:Fin n→Fin n→Fin n→ℝ)
    (h12:∀ i j k,f i j k=f j i k) (h23:∀ i j k,f i j k=f i k j)
    (e:Equiv.Perm (Fin n)):
    tripleSum n (fun i j k=>f (e i) (e j) (e k))=tripleSum n f:=by
  have he:=allTriple_perm f e
  rw [allTriple_eq _ (fun i j k=>h12 (e i) (e j) (e k)) (fun i j k=>h23 (e i) (e j) (e k)),
      allTriple_eq f h12 h23] at he
  linarith

lemma sum_fin_nat (n:ℕ) (f:ℕ→ℝ):
    (∑ i:Fin n,f i.val)=∑ i∈Finset.range n,f i:=by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

lemma sum_choose_col (n r:ℕ) : (∑ i ∈ Finset.range n, (i.choose r:ℝ))=(n.choose (r+1):ℝ):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ,Nat.cast_add]
    ring

lemma sum_lt_fin {n:ℕ} (k:Fin n) (f:ℕ→ℝ):
    (∑ j:Fin n,if j<k then f j.val else 0)=∑ j∈Finset.range k.val,f j:=by
  rw [Finset.sum_fin_eq_sum_range]
  have he : (Finset.range n).filter (fun j=>j<k.val)=Finset.range k.val:=by
    ext i; simp; omega
  rw [←he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [dif_pos (Finset.mem_range.mp hi)]
  rfl

lemma sum_lt_const {n:ℕ} (k:Fin n) (c:ℝ):
    (∑ j:Fin n,if j<k then c else 0)=(k.val:ℝ)*c:=by
  rw [sum_lt_fin k (fun _=>c)]
  simp

lemma sum_ge_const {n:ℕ} (k:Fin n) (c:ℝ):
    (∑ j:Fin n,if k≤j then c else 0)=((n:ℝ)-(k.val:ℝ))*c:=by
  have h : (∑ j:Fin n,if k≤j then c else 0)+(∑ j:Fin n,if j<k then c else 0)=(n:ℝ)*c:=by
    rw [←Finset.sum_add_distrib]
    have he (j:Fin n):(if k≤j then c else 0)+(if j<k then c else 0)=c:=by
      by_cases h:j<k <;> simp_all [not_lt]
    simp_rw [he]
    simp
  rw [sum_lt_const] at h
  linarith

theorem pairSum_const (n:ℕ) (c:ℝ):pairSum n (fun _ _=>c)=(n.choose 2:ℝ)*c:=by
  unfold pairSum
  rw [Finset.sum_comm]
  simp_rw [sum_lt_const,←Finset.sum_mul]
  have he : (∑ j:Fin n,(j.val:ℝ))=(n.choose 2:ℝ):=by
    rw [sum_fin_nat n (fun j:ℕ=>(j:ℝ)),←sum_choose_col n 1]
    simp [Nat.choose_one_right]
  rw [he]

theorem tripleSum_const (n:ℕ) (c:ℝ):tripleSum n (fun _ _ _=>c)=(n.choose 3:ℝ)*c:=by
  unfold tripleSum
  calc
    _ = ∑ k:Fin n,∑ j:Fin n,∑ i:Fin n,if i<j ∧ j<k then c else 0:=by
      rw [Finset.sum_comm]
      -- swap the two inner sums, then the two outer
      calc
        _ = ∑ j:Fin n,∑ k:Fin n,∑ i:Fin n,if i<j ∧ j<k then c else 0:=by
          apply Finset.sum_congr rfl; intro j hj; rw [Finset.sum_comm]
        _ = _:=by rw [Finset.sum_comm]
    _ = ∑ k:Fin n,∑ j:Fin n,if j<k then (j.val:ℝ)*c else 0:=by
      congr 1; funext k; congr 1; funext j
      by_cases hj:j<k
      · simp only [hj,and_true,if_true]; exact sum_lt_const j c
      · simp [hj]
    _ = ∑ k:Fin n,(k.val.choose 2:ℝ)*c:=by
      congr 1; funext k
      rw [sum_lt_fin k (fun j=> (j:ℝ)*c),←Finset.sum_mul,←sum_choose_col k.val 1]
      simp [Nat.choose_one_right]
    _ = _:=by rw [←Finset.sum_mul,sum_fin_nat n (fun j:ℕ=>(j.choose 2:ℝ)),sum_choose_col n 2]

#print axioms pairSum_perm
#print axioms tripleSum_perm
#print axioms pairSum_const
#print axioms tripleSum_const
end Pickands
