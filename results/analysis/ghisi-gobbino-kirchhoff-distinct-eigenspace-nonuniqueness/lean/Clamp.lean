import Mathlib.Tactic.Choose
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.Instances.Real.Lemmas
open Set
namespace Departure
theorem inverse {S : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn S (Icc 0 T)) (hd : StrictAntiOn S (Icc 0 T)) :
    ∃ r : ℝ → ℝ, (∀ s, r s ∈ Icc 0 T) ∧ (∀ t ∈ Icc 0 T, r (S t) = t) ∧
      (∀ s, S 0 ≤ s → r s = 0) ∧ (∀ s u, |S (r s)-S (r u)| ≤ |s-u|) := by
  have h0 := left_mem_Icc.mpr hT
  have h1 := right_mem_Icc.mpr hT
  have h := hd.antitoneOn h0 h1 hT
  let c (s : ℝ) := max (min s (S 0)) (S T)
  have ex (s : ℝ) : ∃ t ∈ Icc 0 T, S t = c s :=
    intermediate_value_Icc' hT hc (show c s ∈ Icc (S T) (S 0) from
      ⟨le_max_right _ _,max_le (min_le_right _ _) h⟩)
  choose r hr he using ex
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro t ht
    apply hd.injOn (hr _) ht
    rw [he]
    unfold c
    rw [min_eq_left (hd.antitoneOn h0 ht ht.1), max_eq_left (hd.antitoneOn ht h1 ht.2)]
  · intro s hs
    apply hd.injOn (hr _) h0
    rw [he]
    unfold c
    rw [min_eq_right hs, max_eq_left h]
  · intro s u
    rw [he, he]
    unfold c
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    exact (abs_min_sub_min_le_max s (S 0) u (S 0)).trans (max_le le_rfl (by simpa using abs_nonneg (s-u)))
end Departure
