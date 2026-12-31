import Weighted
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Set
namespace Layered

theorem splitH_continuous (u v : ℝ) : Continuous (splitH u v) := by
  have he : splitH u v = fun x => Real.negMulLog x + Real.negMulLog (1-x) +
      x*Real.log u + (1-x)*Real.log v := by
    funext x
    simp [splitH,binaryH,Real.negMulLog_eq_neg]
    ring
  rw [he]
  fun_prop

theorem splitH_deriv (u v x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    deriv (splitH u v) x = Real.log (1-x) - Real.log x + Real.log u - Real.log v := by
  have h1 : (1-x) ≠ 0 := by linarith
  have hA := Real.hasDerivAt_negMulLog hx.ne'
  have hB := (Real.hasDerivAt_negMulLog h1).comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
  have hC := (hasDerivAt_id x).mul_const (Real.log u)
  have hD := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).mul_const (Real.log v)
  have h := (((hA.add hB).add hC).add hD).deriv
  convert h using 1
  · congr 1
    funext y
    simp [splitH,binaryH,Real.negMulLog_eq_neg,Function.comp_def]
    ring
  · ring

theorem splitH_peak_between {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < u/(u+v) ∧ u/(u+v) < 1 := by
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem splitH_increases {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    StrictMonoOn (splitH u v) (Icc 0 (u/(u+v))) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (splitH_continuous u v).continuousOn
  intro x hx
  rw [interior_Icc,mem_Ioo] at hx
  have hx' : x < 1 := hx.2.trans (splitH_peak_between hu hv).2
  rw [splitH_deriv u v x hx.1 hx']
  have hmul := (lt_div_iff₀ (by positivity : 0 < u+v)).mp hx.2
  have hbig : x*v < (1-x)*u := by nlinarith
  have hh := Real.log_lt_log (mul_pos hx.1 hv) hbig
  rw [Real.log_mul hx.1.ne' hv.ne',Real.log_mul (by linarith : 1-x≠0) hu.ne'] at hh
  linarith

theorem splitH_decreases {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    StrictAntiOn (splitH u v) (Icc (u/(u+v)) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (splitH_continuous u v).continuousOn
  intro x hx
  rw [interior_Icc,mem_Ioo] at hx
  have hxp : 0 < x := (splitH_peak_between hu hv).1.trans hx.1
  rw [splitH_deriv u v x hxp hx.2]
  have hmul := (div_lt_iff₀ (by positivity : 0 < u+v)).mp hx.1
  have hbig : (1-x)*u < x*v := by nlinarith
  have hh := Real.log_lt_log (mul_pos (sub_pos.mpr hx.2) hu) hbig
  rw [Real.log_mul hxp.ne' hv.ne',Real.log_mul (by linarith : 1-x≠0) hu.ne'] at hh
  linarith

theorem splitH_peak {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    splitH u v (u/(u+v)) = Real.log (u+v) := by
  have huv : 0 < u+v := by positivity
  have e : 1-u/(u+v) = v/(u+v) := by field_simp; ring
  unfold splitH binaryH
  rw [e,Real.log_div hu.ne' huv.ne',Real.log_div hv.ne' huv.ne']
  field_simp
  ring

end Layered

