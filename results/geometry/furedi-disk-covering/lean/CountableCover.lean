import FiniteCover
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OSP.Furedi

open scoped BigOperators

theorem prefix_mass (r : ℕ → ℝ) (n : ℕ) :
    weights ((List.range n).map r) = ∑ i ∈ Finset.range n, r i^2 := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    rw [List.range_succ, Finset.sum_range_succ]
    unfold weights at ih ⊢
    simpa [List.map_append, List.sum_append] using ih

/-- A countable sequence with squared mass at least 49/20 has a finite initial segment
whose disks can be placed to cover the unit disk. An infinite squared sum is also allowed. -/
theorem countable_cover_unit_disk (rects : RectangleSources) (two : TwoCapSource)
    (fekete : FeketeSmallRect) (r : ℕ → ℝ) (hr : ∀ i, 0≤r i)
    (hw : ¬ Summable (fun i => r i^2) ∨ (49:ℝ)/20 ≤ ∑' i, r i^2) :
    ∃ n, Coverable ((List.range n).map r) unitDisk := by
  have hex : ∃ n, certifiedMass ≤ ∑ i ∈ Finset.range n, r i^2 := by
    by_contra! h
    have hh : ∀ n, (∑ i ∈ Finset.range n, r i^2) ≤ certifiedMass := fun n => (h n).le
    have hs := summable_of_sum_range_le (f:=fun i => r i^2) (fun _ => sq_nonneg _) hh
    rcases hw with e|e
    · exact e hs
    · exact (not_le_of_gt certifiedMass_strict) (e.trans (Real.tsum_le_of_sum_range_le
        (f:=fun i => r i^2) (fun _ => sq_nonneg _) hh))
  obtain ⟨n,hn⟩ := hex
  refine ⟨n,finite_cover_unit_disk rects two fekete _ ?_ ((prefix_mass r n).symm ▸ hn)⟩
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact hr j

theorem finite_cover_at_49_20 (rects : RectangleSources) (two : TwoCapSource)
    (fekete : FeketeSmallRect) (rs : List ℝ) (hr : ∀ r ∈ rs, 0≤r)
    (hw : (49:ℝ)/20≤weights rs) : Coverable rs unitDisk :=
  finite_cover_unit_disk rects two fekete rs hr (certifiedMass_strict.le.trans hw)

#print axioms finite_cover_at_49_20

#print axioms countable_cover_unit_disk
end OSP.Furedi
