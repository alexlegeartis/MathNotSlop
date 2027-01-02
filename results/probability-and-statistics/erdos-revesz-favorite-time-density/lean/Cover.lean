import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
open Finset
namespace ER
open scoped Classical in
theorem cover (tie start : ℕ → Prop) (survive : ℕ → ℕ → Prop)
    (hm : ∀ t i j, i ≤ j → survive t j → survive t i)
    (hw : ∀ n, 0 < n → tie n → ∃ t, 0 < t ∧ t ≤ n ∧ start t ∧ survive t (n-t))
    (N r : ℕ) :
    min ((Icc 1 N).filter tie).card r ≤
      ∑ t ∈ Icc 1 N, if start t then ((range r).filter (survive t)).card else 0 := by
  classical
  let A := Icc 1 N
  let J := fun t => (range r).filter (survive t)
  let B := fun t => if start t then (J t).image (fun j => t+j) else ∅
  by_cases H : ∃ t ∈ A, start t ∧ survive t r
  · obtain ⟨t,ht,hs,hr⟩ := H
    have E : J t = range r := filter_eq_self.mpr fun i hi =>
      hm t i r (mem_range.mp hi).le hr
    apply le_trans (min_le_right _ _)
    have h := single_le_sum (f := fun i => if start i then (J i).card else 0)
      (fun _ _ => Nat.zero_le _) ht
    rw [if_pos hs,E,card_range] at h
    exact h
  have S : A.filter tie ⊆ A.biUnion B := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    obtain ⟨t,ht,htn,hs,hv⟩ := hw n hl hb
    have ha' : t ∈ A := mem_Icc.mpr ⟨ht,htn.trans hu⟩
    have hj : n-t < r := by
      by_contra! e
      exact H ⟨t,ha',hs,hm t _ _ e hv⟩
    refine mem_biUnion.mpr ⟨t,ha',?_⟩
    simp only [B,if_pos hs]
    exact mem_image.mpr ⟨n-t,mem_filter.mpr ⟨mem_range.mpr hj,hv⟩,Nat.add_sub_of_le htn⟩
  refine (min_le_left _ _).trans ((card_le_card S).trans (card_biUnion_le.trans ?_))
  apply sum_le_sum
  intro i _
  by_cases h : start i
  · simp only [B,if_pos h]; exact card_image_le
  · simp [B,h]
end ER
