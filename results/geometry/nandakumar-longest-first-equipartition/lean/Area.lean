import Per
import Mathlib.Analysis.Convex.Measure
open Set MeasureTheory
namespace GreedyCut
local instance : Measure.IsAddHaarMeasure (volume : Measure Pt) := Measure.prod.instIsAddHaarMeasure _ _
variable {A B K : Set Pt}
lemma body_pos (c : IsCompact A) (v : Convex ℝ A) (p : 0 < areaR A) : bodyR A := by
  refine ⟨c,v,?_⟩
  by_contra h
  have e := Set.not_nonempty_iff_eq_empty.mp h
  have z : volume (frontier A) = 0 := v.addHaar_frontier (μ:=volume)
  rw [frontier,c.isClosed.closure_eq,e,diff_empty] at z
  simp [areaR,z] at p
lemma derive_area (a : bodyR A) (b : bodyR B)
    (d : Disjoint (interior A) (interior B)) (cover : A ∪ B = K) :
    areaR A + areaR B = areaR K := by
  have i := (seam_frontiers a.1.isClosed b.1.isClosed
    ((a.2.1.closure_interior_eq_closure_of_nonempty_interior a.2.2).trans a.1.isClosed.closure_eq)
    ((b.2.1.closure_interior_eq_closure_of_nonempty_interior b.2.2).trans b.1.isClosed.closure_eq)
    d cover).2
  have z : volume (A ∩ B) = 0 := by
    rw [← i]
    exact measure_mono_null inter_subset_left (a.2.1.addHaar_frontier (μ:=volume))
  have r := measureReal_union_add_inter b.1.isClosed.measurableSet
    (a.1.measure_lt_top (μ:=volume)).ne (b.1.measure_lt_top (μ:=volume)).ne
  rw [cover,show volume.real (A ∩ B) = 0 by simp [measureReal_def,z],add_zero] at r
  exact r.symm
end GreedyCut
