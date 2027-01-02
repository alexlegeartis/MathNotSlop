import Per
open Set MeasureTheory
open scoped ENNReal
namespace GreedyCut
lemma fin_bd {n : ℕ} (v : Fin n → Pt)
    (h : ∀ x ∈ frontier (region v), ∃ i s, s ∈ Icc (0:ℝ) 1 ∧ x = edge v i s) :
    H1 (bdR (region v)) ≠ ∞ := by
  let F := fun i => segment ℝ (toEuclid (v i)) (toEuclid (v (next i)))
  have m : H1 (⋃ i ∈ (univ : Set (Fin n)), F i) < ∞ := by
    apply measure_biUnion_lt_top (finite_univ)
    intro i _
    rw [show H1 (F i) = _ from hausdorffMeasure_segment (toEuclid (v i)) (toEuclid (v (next i)))]
    exact edist_lt_top _ _
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_) m
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,s,hs,rfl⟩ := h x hx
  refine mem_iUnion₂.mpr ⟨i,mem_univ _,1-s,s,sub_nonneg.mpr hs.2,hs.1,by ring,?_⟩
  ext j
  fin_cases j <;> simp [toEuclid,edge,mix]
lemma fin_pieces {A B K : Set Pt} {x y : Plane} (k : H1 (bdR K) ≠ ∞)
    (u : bdR A ∪ bdR B = bdR K ∪ segment ℝ x y) :
    H1 (bdR A) ≠ ∞ ∧ H1 (bdR B) ≠ ∞ := by
  have m : H1 (bdR A ∪ bdR B) < ∞ := by
    rw [u]
    refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr k,?_⟩)
    rw [show H1 (segment ℝ x y) = edist x y from hausdorffMeasure_segment x y]
    exact edist_lt_top _ _
  exact ⟨ne_of_lt (lt_of_le_of_lt (measure_mono subset_union_left) m),
         ne_of_lt (lt_of_le_of_lt (measure_mono subset_union_right) m)⟩
end GreedyCut
