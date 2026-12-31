import UpperSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open scoped ENNReal NNReal Topology BigOperators Interval
open MeasureTheory Filter Set
namespace BCI
noncomputable section
def good (c r ω : ℝ) : Set ℝ :=
  Ioc (c-r) (c+r) ∩ {x | 1/2 ≤ |Real.cos (ω*(x-c))|}
theorem good_meas (c r ω : ℝ) : MeasurableSet (good c r ω) := by
  apply measurableSet_Ioc.inter
  exact measurableSet_le measurable_const (by fun_prop)
theorem good_abs {c r ω x : ℝ} (hx : x ∈ good c r ω) : |x-c| ≤ r := by
  rw [good] at hx
  exact abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
theorem cos_sq_integral {ω c r : ℝ} (hω : 0 < ω) (hr : 0 < r) :
    r - 1/(2*ω) ≤ ∫ x in c-r..c+r, Real.cos (ω*(x-c))^2 := by
  let F : ℝ → ℝ := fun x => (x-c)/2 + Real.sin (2*ω*(x-c))/(4*ω)
  have hD (x : ℝ) : HasDerivAt F (Real.cos (ω*(x-c))^2) x := by
    have h1 := (hasDerivAt_id x).sub_const c
    have h2 := h1.const_mul (2*ω)
    have h3 := (Real.hasDerivAt_sin (2*ω*(x-c))).comp x h2
    have h4 := (h1.div_const (2:ℝ)).add (h3.div_const (4*ω))
    have hformula : 1/2+Real.cos (2*ω*(x-c))*(2*ω*1)/(4*ω)=Real.cos (ω*(x-c))^2 := by
      rw [show 2*ω*(x-c)=2*(ω*(x-c)) by ring,Real.cos_two_mul]
      field_simp
      ring
    rw [hformula] at h4
    exact h4
  have heq : ∫ x in c-r..c+r, Real.cos (ω*(x-c))^2 = F (c+r)-F (c-r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      ((show Continuous (fun x : ℝ => Real.cos (ω*(x-c))^2) by fun_prop).intervalIntegrable _ _)
  rw [heq]
  dsimp [F]
  have hs₁ := Real.neg_one_le_sin (2*ω*(c+r-c))
  have hs₂ := Real.sin_le_one (2*ω*(c-r-c))
  have hden : 0 < 4*ω := by positivity
  have ha := div_le_div_of_nonneg_right hs₁ hden.le
  have hb := div_le_div_of_nonneg_right hs₂ hden.le
  have he : (-(1:ℝ))/(4*ω) - 1/(4*ω) = -(1/(2*ω)) := by field_simp <;> norm_num
  linarith only [ha,hb,he]
theorem good_measure_real {c r ω : ℝ} (hr : 0 < r) (hω : 0 < ω)
    (hωr : 2 ≤ ω*r) : r/4 ≤ volume.real (good c r ω) := by
  let s := Ioc (c-r) (c+r)
  let G := good c r ω
  let v : ℝ → ℝ := fun x => Real.cos (ω*(x-c))^2
  have hs : MeasurableSet s := measurableSet_Ioc
  have hG : MeasurableSet G := good_meas ..
  have hsub : G ⊆ s := inter_subset_left
  have hle : c-r ≤ c+r := by linarith
  have hsfin : volume s < ⊤ := by dsimp [s]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hGfin : volume G < ⊤ := (measure_mono hsub).trans_lt hsfin
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hvi : IntegrableOn v s volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (hv.intervalIntegrable _ _)
  have hu : Integrable (s.indicator v) volume := hvi.integrable_indicator hs
  have hconst : Integrable (s.indicator (fun _ : ℝ => (1/4:ℝ))) volume :=
    (integrableOn_const (C := (1/4:ℝ)) hsfin.ne).integrable_indicator hs
  have hconstG : Integrable (G.indicator (fun _ : ℝ => (1:ℝ))) volume :=
    (integrableOn_const (C := (1:ℝ)) hGfin.ne).integrable_indicator hG
  have hm (x : ℝ) : s.indicator v x ≤
      s.indicator (fun _ : ℝ => (1/4:ℝ)) x + G.indicator (fun _ : ℝ => (1:ℝ)) x := by
    by_cases hxs : x ∈ s
    · by_cases hxG : x ∈ G
      · simp only [indicator_of_mem hxs,indicator_of_mem hxG,v]
        have h := Real.abs_cos_le_one (ω*(x-c))
        have hsq := sq_le_sq' (show -1 ≤ Real.cos (ω*(x-c)) from Real.neg_one_le_cos _) (Real.cos_le_one _)
        nlinarith only [hsq]
      · simp only [indicator_of_mem hxs,indicator_of_notMem hxG,v]
        have h : |Real.cos (ω*(x-c))| < 1/2 := by
          by_contra! hh
          exact hxG ⟨hxs,hh⟩
        have hsq := sq_le_sq' (show -(1/2:ℝ) ≤ Real.cos (ω*(x-c)) by
          linarith [neg_le_abs (Real.cos (ω*(x-c)))]) ((le_abs_self _).trans h.le)
        nlinarith only [hsq]
    · have hnot : x ∉ G := fun h => hxs (hsub h)
      simp [indicator_of_notMem hxs,indicator_of_notMem hnot]
  have hmono := integral_mono hu (hconst.add hconstG) hm
  change (∫ x, s.indicator v x) ≤ (∫ x, s.indicator (fun _ : ℝ => (1/4:ℝ)) x + G.indicator (fun _ : ℝ => (1:ℝ)) x) at hmono
  rw [integral_indicator hs, integral_add hconst hconstG,
    integral_indicator_const _ hs, integral_indicator_const _ hG] at hmono
  change (∫ x in s, v x) ≤ volume.real s * (1/4) + volume.real G * 1 at hmono
  have hsreal : volume.real s = 2*r := by
    dsimp [s]; rw [Real.volume_real_Ioc_of_le hle]; ring
  rw [hsreal,mul_one] at hmono
  have hl := cos_sq_integral hω hr (c := c)
  change r-1/(2*ω) ≤ ∫ x in c-r..c+r, v x at hl
  rw [intervalIntegral.integral_of_le hle] at hl
  change r-1/(2*ω) ≤ ∫ x in s, v x at hl
  have hδ : 1/(2*ω) ≤ r/4 := (div_le_iff₀ (by positivity)).2 (by nlinarith only [hωr])
  linarith only [hmono,hl,hδ]
theorem good_measure {c r ω : ℝ} (hr : 0 < r) (hω : 0 < ω)
    (hωr : 2 ≤ ω*r) : ENNReal.ofReal (r/4) ≤ volume (good c r ω) := by
  have hfin : volume (good c r ω) ≠ ⊤ := ne_of_lt
    ((measure_mono (inter_subset_left : good c r ω ⊆ Ioc (c-r) (c+r))).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  rw [← ofReal_measureReal hfin]
  exact ENNReal.ofReal_le_ofReal (good_measure_real hr hω hωr)
end
end BCI
