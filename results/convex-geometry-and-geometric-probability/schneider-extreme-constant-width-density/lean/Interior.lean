import WidthSemantics
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
open Set
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem width_interior {W : Set E} (hw : Width W) : (interior W).Nonempty := by
  apply hw.2.1.interior_nonempty_iff_affineSpan_eq_top.mpr
  have hn : (↑(affineSpan ℝ W) : Set E).Nonempty := hw.2.2.1.mono (subset_affineSpan ℝ W)
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty hn).mp
  apply Submodule.eq_top_iff'.mpr
  intro x
  by_cases hx : x=0
  · rw [hx]; exact Submodule.zero_mem _
  let u := direction x hx
  obtain ⟨a,ha,b,hb,hab⟩ := hw.2.2.2.2 u
  have h := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ ha) (mem_affineSpan ℝ hb)
  change a-b∈(affineSpan ℝ W).direction at h
  rw [hab] at h
  rw [← direction_mul x hx]
  exact Submodule.smul_mem _ _ h
theorem slab_interior {W : Set E} (hw : SlabWidth W) : (interior W).Nonempty :=
  width_interior ((width_iff_slab W).mpr hw)
end CW
