import Orbit
open Filter Topology Set NormedSpace TopologicalSpace
open scoped Pointwise ComplexOrder
namespace Helson
noncomputable section
variable {E : Set ℂ}
lemma orbitK_bound (g : ZSpace E) : orbitK g ⊆ Metric.closedBall 0 ‖g‖ := by
  intro x hx
  change x=0 ∨ x∈Set.range (fun n : ℤ=>shiftZ n g) at hx
  rcases hx with rfl|⟨n,rfl⟩
  · change dist (0:C0) 0 ≤ ‖g.val‖
    rw [dist_self]; exact norm_nonneg g.val
  · change dist (shift n g.val) (0:C0) ≤ ‖g.val‖
    rw [dist_zero_right,LinearIsometryEquiv.norm_map]
lemma orbitW_interp (D : C0Dual) (K : KreinInput) (F : DFJPInput) (g : ZSpace E) : Nonempty (Interp (orbitW g)) := by
  have hB : Bornology.IsBounded (orbitW g) := hull_bounded (Z:=ZSpace E) (orbitK g) ‖g‖ (orbitK_bound g)
  have hK : (orbitK g).Countable := (Set.countable_range (fun n : ℤ=>shiftZ n g)).insert 0
  have hS : IsSeparable (orbitW g) := hull_separable (Z:=ZSpace E) (orbitK g) hK
  have hW : IsCompact (closure (toWeakSpace ℂ (ZSpace E) '' orbitW g)) := @K (ZSpace E) _ _ _ (orbitK g) (orbit_weak D g)
  have h0 : (0:ZSpace E) ∈ orbitW g := subset_closedAbsConvexHull (show (0:ZSpace E) ∈ orbitK g from Or.inl rfl)
  exact @F (ZSpace E) _ _ _ (orbitW g) h0 absConvex_convexClosedHull hB hS hW
end
end Helson
