import Insertion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.FinRange

noncomputable section
open List Finset
open scoped BigOperators
namespace Johnson

theorem total_count {α : Type*} [Fintype α] [DecidableEq α] [BEq α] [LawfulBEq α] (w : List α) :
    ∑ a : α,w.count a = w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hc (a : α) : (x::w).count a=w.count a+(if x=a then 1 else 0) := by
      simp [List.count_cons,beq_iff_eq,add_comm]
    simp_rw [hc]
    rw [Finset.sum_add_distrib,ih]
    simp [eq_comm]

theorem sum_high (d h : ℕ) (hh : h≤d) :
    ∑ a : Fin d,(if a.val<h then 1 else 0 : ℕ) = h := by
  induction d generalizing h with
  | zero =>
    have e : h=0 := by omega
    subst h
    simp
  | succ d ih =>
    cases h with
    | zero => simp
    | succ h =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.zero_lt_succ,if_true,Fin.val_succ,Nat.succ_lt_succ_iff]
      rw [ih h (by omega)]
      omega

def extensionCounts (d q h : ℕ) (a : Fin d) : ℕ :=
  q+if a.val<h then 1 else 0

theorem extension_bounds (d q h : ℕ) (a : Fin d) :
    q≤extensionCounts d q h a ∧ extensionCounts d q h a≤q+1 := by
  unfold extensionCounts
  split <;> omega

theorem extension_sum (d q h : ℕ) (hh : h≤d) :
    ∑ a : Fin d,extensionCounts d q h a=d*q+h := by
  unfold extensionCounts
  rw [Finset.sum_add_distrib,sum_high d h hh]
  simp [Nat.mul_comm]

theorem count_transfer {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (e : α ≃ β) (w : List α) (b : β) :
    (w.map e).count b=w.count (e.symm b) := by
  conv_lhs => rw [←e.apply_symm_apply b]
  exact List.count_map_of_injective w e e.injective (e.symm b)

theorem extend_level {t d q h : ℕ} (v : List (Fin t)) (hv : CSF v)
    (hn : v≠[]) (hb : ∀ a,q≤v.count a ∧ v.count a≤q+1)
    (hh : h≤d) (hq : q+1≤v.length) :
    ∃ w : List (Fin (t+d)),w.length=v.length+d*q+h ∧ Level w ∧ CSF w := by
  let c := extensionCounts d q h
  have hc : ∀ a,c a≤v.length := fun a=>(extension_bounds d q h a).2.trans hq
  obtain ⟨w,hsf,hpr,hold,hnew⟩ := gap_insertion v hv hn c hc
  have hbound (a : Fin t ⊕ Fin d) : q≤w.count a ∧ w.count a≤q+1 := by
    cases a with
    | inl a => rw [hold]; exact hb a
    | inr a => rw [hnew]; exact extension_bounds d q h a
  have hOld : ∑ a : Fin t,w.count (Sum.inl a)=v.length := by
    simp_rw [hold]; exact total_count v
  have hNew : ∑ a : Fin d,w.count (Sum.inr a)=d*q+h := by
    simp_rw [hnew]; exact extension_sum d q h hh
  have hlen := total_count w
  rw [Fintype.sum_sum_type,hOld,hNew] at hlen
  let e : Fin t ⊕ Fin d ≃ Fin (t+d) := finSumFinEquiv
  refine ⟨w.map e,?_ ,?_ ,csf_equiv e hsf⟩
  · rw [List.length_map,←hlen]
    omega
  · intro a b
    rw [count_transfer, count_transfer]
    exact (hbound (e.symm a)).2.trans (Nat.add_le_add_right (hbound (e.symm b)).1 1)

theorem distinct_word (k n : ℕ) (hn : n≤k) :
    ∃ w : List (Fin k),w.length=n ∧ Level w ∧ CSF w := by
  let w := (List.finRange k).take n
  have hnodup : w.Nodup := List.Nodup.sublist (List.take_sublist _ _) (List.nodup_finRange _)
  refine ⟨w,by simp [w, min_eq_left hn],?_,csf_nodup hnodup⟩
  intro a b
  have ha := (List.nodup_iff_count_le_one.mp hnodup) a
  omega

end Johnson
