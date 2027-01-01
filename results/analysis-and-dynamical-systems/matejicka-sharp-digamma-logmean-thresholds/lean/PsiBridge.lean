import Model
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
namespace Matejicka
/-- The modeled real digamma equals the classical logarithmic derivative
of Euler's gamma function throughout the actual domain of the question. -/
theorem psi_eq_gamma_ratio {x : ℝ} (hx : 0 < x) :
    psi x = deriv Real.Gamma x/Real.Gamma x := by
  have hd : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds hx)
  exact (hd.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne').deriv
end Matejicka
