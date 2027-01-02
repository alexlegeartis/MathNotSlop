import Geo
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Topology
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace GreedyCut
def bdR (A : Set Pt) := toEuclid '' frontier A
abbrev H1 : Measure Plane := Measure.hausdorffMeasure 1
lemma seam_length {A B K : Set Pt} {x y : Pt}
    (hm : MeasurableSet (bdR B))
    (hs : MeasurableSet (segment ℝ (toEuclid x) (toEuclid y)))
    (fa : H1 (bdR A) ≠ ∞) (fb : H1 (bdR B) ≠ ∞) (fk : H1 (bdR K) ≠ ∞)
    (u : bdR A ∪ bdR B = bdR K ∪ segment ℝ (toEuclid x) (toEuclid y))
    (i : bdR A ∩ bdR B = segment ℝ (toEuclid x) (toEuclid y))
    (j : bdR K ∩ segment ℝ (toEuclid x) (toEuclid y) ⊆ {toEuclid x,toEuclid y}) :
    perR A + perR B = perR K + 2 * dist (toEuclid x) (toEuclid y) := by
  have z := measureReal_union_add_inter hm fa fb
  rw [u,i] at z
  have he : H1 (segment ℝ (toEuclid x) (toEuclid y)) = edist (toEuclid x) (toEuclid y) :=
    hausdorffMeasure_segment _ _
  have f : H1 (segment ℝ (toEuclid x) (toEuclid y)) ≠ ∞ := by
    rw [he]; exact edist_ne_top _ _
  have t := measureReal_union_add_inter hs fk f
  have hn : H1 (bdR K ∩ segment ℝ (toEuclid x) (toEuclid y)) = 0 := by
    apply measure_mono_null j
    have zero (v : Plane) : H1 {v} = 0 := by simpa [H1] using (hausdorffMeasure_segment v v)
    rw [← Set.singleton_union]; exact measure_union_null (zero _) (zero _)
  change H1.real (bdR A) + H1.real (bdR B) = H1.real (bdR K) + _
  have l : H1.real (segment ℝ (toEuclid x) (toEuclid y)) = dist (toEuclid x) (toEuclid y) := by
    rw [measureReal_def, he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have h0 : H1.real (bdR K ∩ segment ℝ (toEuclid x) (toEuclid y)) = 0 := by
    rw [measureReal_def, hn]; rfl
  rw [h0, add_zero] at t
  rw [← z,t,l]; ring
end GreedyCut
namespace GreedyCut
lemma seam_frontiers {A B K : Set Pt}
    (ca : IsClosed A) (cb : IsClosed B)
    (ra : closure (interior A) = A) (rb : closure (interior B) = B)
    (d : Disjoint (interior A) (interior B)) (cover : A ∪ B = K) :
    frontier A ∪ frontier B = frontier K ∪ (A ∩ B) ∧
    frontier A ∩ frontier B = A ∩ B := by
  have aux {U W : Set Pt} (r : closure (interior W) = W)
      (g : Disjoint (interior U) (interior W)) : W ⊆ (interior U)ᶜ := by
    have h : interior W ⊆ (interior U)ᶜ := fun _ hw hu => Set.disjoint_left.mp g hu hw
    simpa only [r] using (closure_minimal h isOpen_interior.isClosed_compl)
  have ab := aux rb d
  have ba := aux ra d.symm
  subst K
  have side {U W : Set Pt} (cw : IsClosed W) {z : Pt}
      (h : z ∈ interior (U ∪ W)) (hn : z ∉ W) : z ∈ interior U := by
    apply interior_maximal (show interior (U ∪ W) ∩ Wᶜ ⊆ U from
      fun _ hz => (interior_subset hz.1).resolve_right hz.2)
      (isOpen_interior.inter cw.isOpen_compl)
    exact ⟨h,hn⟩
  simp only [frontier, ca.closure_eq, cb.closure_eq, (ca.union cb).closure_eq]
  constructor
  · ext z
    constructor
    · rintro (⟨ha,na⟩|⟨hb,nb⟩)
      · by_cases b : z ∈ B
        · exact Or.inr ⟨ha,b⟩
        · exact Or.inl ⟨Or.inl ha,fun h => na (side cb h b)⟩
      · by_cases a : z ∈ A
        · exact Or.inr ⟨a,hb⟩
        · exact Or.inl ⟨Or.inr hb,fun h => nb (side ca (by rwa [union_comm]) a)⟩
    · rintro (⟨ha|hb,hn⟩|⟨ha,hb⟩)
      · exact Or.inl ⟨ha,fun h => hn (interior_mono subset_union_left h)⟩
      · exact Or.inr ⟨hb,fun h => hn (interior_mono subset_union_right h)⟩
      · exact Or.inl ⟨ha,ab hb⟩
  · ext z
    exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => ⟨⟨h.1,ab h.2⟩,⟨h.2,ba h.1⟩⟩⟩
end GreedyCut
