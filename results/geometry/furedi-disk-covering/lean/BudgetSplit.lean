import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace OSP.Furedi

theorem prefix_budget (xs : List ℝ) (b c : ℝ)
    (hc : 0 ≤ c) (hxs : ∀ a ∈ xs, a ≤ c) (ht : b ≤ xs.sum) :
    ∃ ys zs : List ℝ, xs = ys ++ zs ∧ b ≤ ys.sum ∧ ys.sum ≤ max 0 (b+c) := by
  induction xs generalizing b with
  | nil =>
    simp at ht
    exact ⟨[],[],rfl,by simpa using ht,by simp⟩
  | cons a xs ih =>
    by_cases h : b ≤ 0
    · exact ⟨[],a::xs,rfl,by simpa using h, by simp⟩
    by_cases hab : b ≤ a
    · refine ⟨[a],xs,rfl,by simpa using hab,?_⟩
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact le_trans (by linarith [hxs a (by simp)]) (le_max_right _ _)
    · have htail : b - a ≤ xs.sum := by simp at ht; linarith
      obtain ⟨ys,zs,hd,hlo,hhi⟩ :=
        ih (b-a) (by intro w hw; exact hxs w (by simp [hw])) htail
      refine ⟨a::ys,zs,by simp [hd],?_,?_⟩
      · simp; linarith
      · simp only [List.sum_cons]
        have hh : 0 ≤ b-a+c := by linarith
        rw [max_eq_right hh] at hhi
        exact le_trans (by linarith) (le_max_right _ _)

theorem split_budgets (xs : List ℝ) (n : ℕ) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hxs : ∀ a ∈ xs, a ≤ c)
    (ht : (n+1 : ℝ)*b+n*c ≤ xs.sum) :
    ∃ packs : List (List ℝ), packs.length = n+1 ∧ packs.flatten = xs ∧
      ∀ p ∈ packs, b ≤ p.sum := by
  induction n generalizing xs with
  | zero =>
    exact ⟨[xs],by simp,by simp,by simpa using ht⟩
  | succ n ih =>
    have hneed : b ≤ xs.sum := by
      push_cast at ht
      nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) hb,
        mul_nonneg (show (0:ℝ) ≤ n by positivity) hc]
    obtain ⟨ys,zs,he,hlo,hhi⟩ := prefix_budget xs b c hc hxs hneed
    have hz : ∀ a ∈ zs, a ≤ c := by intro a ha; exact hxs a (by simp [he,ha])
    have hrest : (n+1 : ℝ)*b+n*c ≤ zs.sum := by
      rw [he,List.sum_append] at ht
      rw [max_eq_right (add_nonneg hb hc)] at hhi
      push_cast at ht
      linarith
    obtain ⟨packs,hlen,hflat,hbudget⟩ := ih zs hz hrest
    refine ⟨ys::packs,by simp [hlen],by simp [hflat,he],?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hlo
    · exact hbudget u hu

#print axioms split_budgets
end OSP.Furedi
