import Mean
open MeasureTheory MeasureTheory.Measure Set
namespace RV
lemma normalized (q : O) (μ : Measure Plane) [IsAddHaarMeasure μ] :
    μ.map (act q) = μ := by
  apply mean_invariant
  · have op : IsOpen B := isOpen_lt (by fun_prop : Continuous fun x : Plane => x.1^2+x.2^2)
      continuous_const
    have ne : B.Nonempty := ⟨(0,0),by norm_num [B]⟩
    exact (op.measure_pos μ ne).ne'
  · have hi : IsCompact I := isCompact_Icc
    exact ne_of_lt (lt_of_le_of_lt (measure_mono B_subset) ((hi.prod hi).measure_lt_top))
end RV
