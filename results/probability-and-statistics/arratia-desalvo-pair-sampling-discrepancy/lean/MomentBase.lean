import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PairSampling

-- The two kernels have a common positive bounded base function and a
-- nondecreasing nonnegative negative-log derivative on [0,∞).
structure Base where
  f : ℝ→ℝ
  g : ℝ→ℝ
  cont : Continuous f
  gmeas : Measurable g
  pos : ∀ t:ℝ,0≤t → 0<f t
  le_one : ∀ t:ℝ,0≤t → f t≤1
  deriv : ∀ t:ℝ,0≤t → HasDerivAt f (-g t*f t) t
  gmono : MonotoneOn g (Ici 0)
  gnonneg : ∀ t:ℝ,0≤t → 0≤g t
  linearBound : ∃ K:ℝ,0≤K ∧ ∀ t:ℝ,0≤t → g t≤K*(1+t)

def momentFn (B:Base) (j:ℕ) (r t:ℝ) : ℝ := t^j*B.f t*Real.exp (-r*t)
def moment (B:Base) (j:ℕ) (r:ℝ) : ℝ := ∫ t in Ioi (0:ℝ),momentFn B j r t
lemma momentFn_cont (B:Base) (j:ℕ) (r:ℝ) : Continuous (momentFn B j r) := by unfold momentFn; exact ((continuous_id.pow j).mul B.cont).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
lemma momentFn_pos (B:Base) (j:ℕ) (r:ℝ) {t:ℝ} (ht:0<t) : 0<momentFn B j r t := by unfold momentFn; exact mul_pos (mul_pos (pow_pos ht _) (B.pos t ht.le)) (Real.exp_pos _)
lemma expPow_int (j:ℕ) {r:ℝ} (hr:0<r) : IntegrableOn (fun t:ℝ=>t^j*Real.exp (-r*t)) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(j:ℝ)) (by linarith : -1<(j:ℝ)) zero_lt_one hr
  convert H using 1
  funext t; simp [Real.rpow_natCast,Real.rpow_one]
lemma moment_int (B:Base) (j:ℕ) {r:ℝ} (hr:0<r) : IntegrableOn (momentFn B j r) (Ioi 0) := by
  apply (expPow_int j hr).mono' (momentFn_cont B j r).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (momentFn_pos B j r ht)]
  unfold momentFn; apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le; exact mul_le_of_le_one_right (pow_nonneg ht.le _) (B.le_one t ht.le)
lemma moment_pos (B:Base) (j:ℕ) {r:ℝ} (hr:0<r) : 0<moment B j r := by
  have hpos : 0≤ᵐ[volume.restrict (Ioi (0:ℝ))] momentFn B j r := (ae_restrict_mem measurableSet_Ioi).mono (fun t ht=>(momentFn_pos B j r ht).le)
  apply (integral_pos_iff_support_of_nonneg_ae hpos (moment_int B j hr)).mpr
  have H : Ioi (0:ℝ) ⊆ Function.support (momentFn B j r) := fun t ht=>(momentFn_pos B j r ht).ne'
  have H' := measure_mono (μ:=volume.restrict (Ioi (0:ℝ))) H
  rw [Measure.restrict_apply measurableSet_Ioi,inter_self,Real.volume_Ioi] at H'
  exact ENNReal.zero_lt_top.trans_le H'
lemma moment_deriv (B:Base) (j:ℕ) {r:ℝ} (hr:0<r) : HasDerivAt (moment B j) (-moment B (j+1) r) r := by
  let ν := volume.restrict (Ioi (0:ℝ))
  let F:=fun r t:ℝ=>momentFn B j r t
  let F':=fun r t:ℝ=> -momentFn B (j+1) r t
  have hs : Ioi (r/2)∈𝓝 r:=Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ z in 𝓝 r,AEStronglyMeasurable (F z) ν := Eventually.of_forall (fun z=>(momentFn_cont B j z).aestronglyMeasurable)
  have h'meas : AEStronglyMeasurable (F' r) ν := (momentFn_cont B (j+1) r).neg.aestronglyMeasurable
  have hBound : ∀ᵐ t∂ν,∀ z∈Ioi (r/2),‖F' z t‖≤t^(j+1)*Real.exp (-(r/2)*t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    intro z hz
    change 0<t at ht
    change r/2<z at hz
    change ‖-momentFn B (j+1) z t‖≤_
    rw [norm_neg,Real.norm_eq_abs,abs_of_pos (momentFn_pos B _ _ ht)]
    unfold momentFn; have hw:B.f t≤1:=B.le_one t ht.le
    calc
      _≤t^(j+1)*1*Real.exp (-z*t):=by gcongr
      _≤_:=by rw [mul_one]; gcongr
  have hdiff : ∀ᵐ t∂ν,∀ z∈Ioi (r/2),HasDerivAt (F · t) (F' z t) z := by
    apply Eventually.of_forall
    intro t z hz
    
    have H:=(((hasDerivAt_id z).const_mul (-t)).exp).const_mul (t^j*B.f t)
    have he : (fun x:ℝ=>t^j*B.f t*Real.exp (-t*x))= (fun z=>F z t):=by funext x; unfold F momentFn; ring_nf
    simp only [id_eq,mul_one] at H
    rw [he] at H
    have he' : -momentFn B (j+1) z t = t^j*B.f t*(Real.exp (-t*z)*(-t)) := by unfold momentFn; rw [pow_succ]; ring_nf
    simpa only [F',he'] using H
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas (moment_int B j hr) h'meas hBound
    (expPow_int (j+1) (by linarith : 0<r/2)) hdiff).2
  change HasDerivAt (moment B j) (∫ t in Ioi (0:ℝ), -momentFn B (j+1) r t) r at H
  rwa [integral_neg] at H
end PairSampling
