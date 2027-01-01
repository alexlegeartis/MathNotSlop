import Criteria
open MeasureTheory Set
open scoped ENNReal
namespace Barza
noncomputable section
lemma mass_closed_rectangle (w : Point → ℝ) (x y : ℝ) :
    mass w (Icc 0 x ×ˢ Icc 0 y) = mass w (rectangle x y) := by
  have he : rectangle x y =ᵐ[(volume : Measure Point)] Icc 0 x ×ˢ Icc 0 y :=
    Measure.set_prod_ae_eq (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  unfold mass
  rw [Measure.restrict_congr_set he]
theorem source_closed_rectangles (u v : Point → ℝ) (p q : ℝ) :
    (⨆ x : Positive, ⨆ y : Positive, ENNReal.ofReal
      (domainRatio u v p q (Icc 0 x.val ×ˢ Icc 0 y.val))) = A2 u v p q := by
  simp only [A2, domainRatio, mass_closed_rectangle]
end
end Barza
