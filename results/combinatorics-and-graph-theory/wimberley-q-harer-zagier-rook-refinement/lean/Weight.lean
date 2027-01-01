import Board
import Rank
import Mathlib.Data.Nat.Choose.Basic
namespace WQ
open Finset
noncomputable section
def above (S : Finset ℕ) (j : ℕ) : ℕ := (S.filter fun i => j<i).card
def uncancelled : Board → ℕ
| [] => 0
| r::p => uncancelled p + above (range r.1 \ used p) r.2
def area : Board → ℕ
| [] => 0
| r::p => area p + r.1
def cost : Board → ℕ
| [] => 0
| r::p => cost p + (r.1-(p.length+1)) + above (range r.1 \ used p) r.2

lemma row_length_le {s w : ℕ} {r : Row} {p : Board} (h : Good s w (r::p)) :
    p.length+1 ≤ r.1 := by
  rcases h with ⟨hs,hw,hj,hn,hp⟩
  have H := card_le_card (show insert r.2 (used p) ⊆ range r.1 from by
    intro x hx
    rcases mem_insert.mp hx with he|hm
    · subst x
      exact mem_range.mpr hj
    · exact used_subset hp hm)
  rw [card_insert_of_notMem hn,used_card hp,card_range] at H
  exact H

lemma cost_eq {s w : ℕ} {p : Board} (h : Good s w p) :
    cost p + (p.length+1).choose 2 = uncancelled p + area p := by
  induction p generalizing w with
  | nil => simp [cost,uncancelled,area]
  | cons r p ih =>
    have H := row_length_le h
    rcases h with ⟨hs,hw,hj,hn,hp⟩
    have I := ih hp
    have C : (p.length+1+1).choose 2 = (p.length+1).choose 2 + (p.length+1) := by
      rw [Nat.choose_succ_succ]
      simp [Nat.choose_one_right,Nat.add_comm]
    simp only [cost,uncancelled,area,List.length_cons,C]
    omega

lemma avail_union (s w : ℕ) (p : Board) (hs : s ≤ w) :
    range w \ used p = availOld s p ∪ availNew s w p := by
  ext j
  simp only [availOld,availNew,mem_sdiff,mem_range,mem_union]
  by_cases hu : j ∈ used p <;> by_cases hh : j<s <;> simp_all <;> omega

lemma rank_new {s w j : ℕ} {p : Board} (hs : s ≤ w) (hj : s ≤ j) :
    above (range w \ used p) j = above (availNew s w p) j := by
  unfold above
  congr 1
  ext i
  simp only [availNew,mem_filter,mem_sdiff,mem_range]
  by_cases hu : i ∈ used p <;> simp_all <;> omega

lemma rank_old {s w j : ℕ} {p : Board} (hs : s ≤ w) (hj : j < s) :
    above (range w \ used p) j = above (availOld s p) j + (availNew s w p).card := by
  have he : (range w \ used p).filter (fun k => j<k) =
      (availOld s p).filter (fun k => j<k) ∪ availNew s w p := by
    ext x
    simp only [mem_filter,availOld,availNew,mem_sdiff,mem_range,mem_union]
    by_cases hu : x ∈ used p <;> by_cases hh : x<s <;> simp_all <;> omega
  unfold above
  rw [he,card_union_of_disjoint]
  refine disjoint_left.mpr ?_
  intro x hx hx'
  simp only [mem_filter,availOld,availNew,mem_sdiff,mem_range] at hx hx'
  exact hx'.1.2 hx.1.1

def wt (q : ℝ) (p : Board) : ℝ := q^cost p
lemma new_row {q : ℝ} (hu : q<1) {s a b c : ℕ} {p : Board}
    (hb : 0<b) (hg : Good s (s+a+b) p) (hnew : newCount s p = b-1)
    (hold : oldCount s p = c) :
    ∑ j ∈ availNew s (s+a+b) p, wt q ((s+a+b,j)::p) =
      (q^(a+(s-c))*qnum q (a+1))*wt q p := by
  have hc : c≤s := hold ▸ old_le hg
  have H := count_split s p
  rw [hnew,hold] at H
  have Hc := newAvail_card hg (by omega : s≤s+a+b)
  rw [hnew] at Hc
  have Hc' : (availNew s (s+a+b) p).card = a+1 := by omega
  have hp : s+a+b-(p.length+1) = a+(s-c) := by omega
  calc
    _ = ∑ j ∈ availNew s (s+a+b) p,
        (q^(a+(s-c))*wt q p)*q^(above (availNew s (s+a+b) p) j) := by
      apply sum_congr rfl
      intro j hj
      have Hj : s≤j := by
        simp only [availNew,mem_sdiff,mem_range] at hj
        omega
      simp only [wt,cost,hp,rank_new (by omega : s≤s+a+b) Hj,pow_add]
      ring
    _ = _ := by
      rw [← mul_sum,show (∑ j ∈ availNew s (s+a+b) p, q ^ above (availNew s (s+a+b) p) j) =
        qnum q (availNew s (s+a+b) p).card from rank_qnum hu _,Hc']
      ring

lemma old_row {q : ℝ} (hu : q<1) {s a b c : ℕ} {p : Board}
    (hc : 0<c) (hcs : c≤s) (hg : Good s (s+a+b) p)
    (hnew : newCount s p = b) (hold : oldCount s p = c-1) :
    ∑ j ∈ availOld s p, wt q ((s+a+b,j)::p) =
      (q^(2*a+(s-c))*qnum q (s-c+1))*wt q p := by
  have H := count_split s p
  rw [hnew,hold] at H
  have Hn := newAvail_card hg (by omega : s≤s+a+b)
  rw [hnew] at Hn
  have Hn' : (availNew s (s+a+b) p).card = a := by omega
  have Ho := oldAvail_card hg
  rw [hold] at Ho
  have Ho' : (availOld s p).card = s-c+1 := by omega
  have hp : s+a+b-(p.length+1) = a+(s-c) := by omega
  calc
    _ = ∑ j ∈ availOld s p,
        (q^(2*a+(s-c))*wt q p)*q^(above (availOld s p) j) := by
      apply sum_congr rfl
      intro j hj
      have Hj : j<s := (mem_range.mp (mem_sdiff.mp hj).1)
      simp only [wt,cost,hp,rank_old (by omega : s≤s+a+b) Hj,Hn',pow_add,two_mul]
      ring
    _ = _ := by
      rw [← mul_sum,show (∑ j ∈ availOld s p, q ^ above (availOld s p) j) =
        qnum q (availOld s p).card from rank_qnum hu _,Ho']
      ring
end
end WQ
