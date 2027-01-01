import Tail
open Finset
namespace Strauch
lemma ie_cube {s : ℕ} (z : Fin s → ℝ) :
    (∏ i, (1 - if 1 < z i then (1:ℝ) else 0)) =
    ∑ J ∈ (univ : Finset (Fin s)).powerset, (-1:ℝ)^J.card *
      (if ∀ i ∈ J, 1 < z i then 1 else 0) := by
  rw [Finset.prod_sub (fun _ : Fin s => (1:ℝ)) (fun i => if 1 < z i then 1 else 0) univ]
  refine sum_congr rfl ?_
  intro J _
  simp only [prod_const_one, mul_one]
  by_cases h : ∀ i ∈ J, 1 < z i
  · rw [if_pos h, prod_eq_one (fun i hi => if_pos (h i hi))]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi,hz⟩ := h
    rw [prod_eq_zero hi (if_neg (not_lt.mpr hz))]
lemma shift_coords {s : ℕ} (J : Finset (Fin s)) (z : Fin s → ℝ) (x : ℝ) :
    (∑ i, (z i + if i ∈ J then (1:ℝ) else 0)) < x ↔
      (∑ i, z i) < x - J.card := by
  rw [sum_add_distrib, ← sum_filter]
  simp [lt_sub_iff_add_lt]
end Strauch
