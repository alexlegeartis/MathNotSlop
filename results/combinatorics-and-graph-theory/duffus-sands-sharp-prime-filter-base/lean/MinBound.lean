import Counting
import Scalar
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

theorem min_support {q : ℝ} (hq : 1≤q) (b : ℕ) {e : ℤ}
    (h : (t α:ℤ)*b+e≤∑ a∈mins α,delta a) :
    (t α:ℝ)*q^b+(e:ℝ)*(q-1)*q^b≤minScore q α := by
  have H := support_sum (mins α) delta hq (b:ℤ)
  have hc : (t α:ℝ)*(b:ℝ)+(e:ℝ)≤∑ a∈mins α,(delta a:ℝ) := by exact_mod_cast h
  have hp : 0≤(q-1)*q^b := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hl := mul_le_mul_of_nonneg_right (show (e:ℝ)≤(∑ a∈mins α,(delta a:ℝ))-(t α:ℝ)*(b:ℝ) by linarith) hp
  rw [zpow_natCast] at H
  unfold t minScore at *
  push_cast at H
  nlinarith only [H,hl]
theorem min_lower {q : ℝ} (hq : 1≤q) :
    (t α:ℝ)*q^(r α)≤minScore q α := by
  have h := min_support hq (r α) (e:=0) (by simpa using surplus_ge (α:=α))
  simpa using h
theorem min_extra {q : ℝ} (hq : 1≤q) (h : ¬ChainRest α) :
    (t α:ℝ)*q^(r α+1)≤minScore q α := by
  have hsum : (t α:ℤ)*(r α+1:ℕ)+0≤∑ a∈mins α,delta a := by
    push_cast; simpa using surplus_extra h
  simpa using min_support hq (r α+1) (e:=0) hsum
theorem score_large_cases {q : ℝ} (hq : p1≤q) (hr : 0<r α)
    (h : 4≤t α ∨ t α=2 ∧ 6≤r α ∨ t α=3 ∧ 3≤r α) :
    (Fintype.card α:ℝ)<score q α := by
  have hq1 : 1≤q := by unfold p1 at hq; linarith
  have H := pay_large hq h
  have hc : (t α:ℝ)+r α=Fintype.card α := by exact_mod_cast (parts_card (α:=α))
  rw [hc] at H
  exact H.trans_lt ((min_lower hq1).trans_lt (score_gt_min (by linarith) hr))
theorem score_nonchain_cases {q : ℝ} (hq : p1≤q) (hr : 2≤r α)
    (ht : t α=2 ∨ t α=3) (hc : ¬ChainRest α) :
    (Fintype.card α:ℝ)<score q α := by
  have hq1 : 1≤q := by unfold p1 at hq; linarith
  have H := pay_nonchain hq ht hr
  have hcard : (t α:ℝ)+r α=Fintype.card α := by exact_mod_cast (parts_card (α:=α))
  rw [hcard] at H
  exact H.trans_lt ((min_extra hq1 hc).trans_lt (score_gt_min (by linarith) (by omega)))

theorem score_one_lower {q : ℝ} (hq : 0<q) {b : α} (hb : b∈rest α) :
    minScore q α+q^(delta b)≤score q α := by
  rw [score_split]
  have h := Finset.single_le_sum (f:=fun a=>q^(delta a)) (fun a _=> (zpow_pos hq _).le) hb
  linarith
theorem score_two_lower {q : ℝ} (hq : 0<q) {b c : α}
    (hb : b∈rest α) (hc : c∈rest α) (hne : b≠c) :
    minScore q α+q^(delta b)+q^(delta c)≤score q α := by
  rw [score_split]
  have hsub : ({b,c}:Finset α)⊆rest α := by simp [Finset.insert_subset_iff,hb,hc]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun a=>q^(delta a)) hsub
    (fun x _ _=> (zpow_pos hq (delta x)).le)
  simp [Finset.sum_insert, hne] at h
  linarith
end DS
