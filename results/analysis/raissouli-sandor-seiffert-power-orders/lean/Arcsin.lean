import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Real Set Filter Topology
namespace Seiffert
lemma arcsin_analytic {t : ℝ} (hl : -1 < t) (hu : t < 1) :
    AnalyticAt ℝ Real.arcsin t := by
  have ha := Real.neg_pi_div_two_lt_arcsin.mpr hl
  have hb := Real.arcsin_lt_pi_div_two.mpr hu
  have hn : deriv Real.sin (Real.arcsin t) ≠ 0 := by
    rw [(Real.hasDerivAt_sin _).deriv]
    exact (Real.cos_pos_of_mem_Ioo ⟨ha,hb⟩).ne'
  have hc : AnalyticAt ℝ (Real.arcsin ∘ Real.sin) (Real.arcsin t) := by
    apply analyticAt_id.congr
    filter_upwards [Ioo_mem_nhds ha hb] with x hx
    exact (Real.arcsin_sin hx.1.le hx.2.le).symm
  have hs : AnalyticAt ℝ Real.sin (Real.arcsin t) := Real.analyticAt_sin
  have h := (analyticAt_comp_iff_of_deriv_ne_zero hs hn).mp hc
  rwa [Real.sin_arcsin hl.le hu.le] at h
end Seiffert
