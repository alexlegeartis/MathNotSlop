import Approx
import Version
import Mathlib.Analysis.Analytic.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal
noncomputable section
namespace BlockSums

/-- Marshall–Olkin (1974), explicitly reproduced as J.1, p146 of
Marshall–Olkin–Arnold (2011): same-dimensional nonnegative Schur-concave
convolution, whenever the integrals exist. Here boundedness of K and
density of F guarantee each pointwise integral exists. -/
def SchurConvolution : Prop :=
  ∀ (n : ℕ) (F K : V n→ℝ), IsDensity F → IsDensity K → BoundedFn K →
      SchurConcave F → SchurConcave K → SchurConcave (conv F K)

/-- Driver (2010), Theorem 9.2 (Heat Kernel Smoothing), specialized to
square-integrable real functions for a nondegenerate finite-dimensional
Gaussian probability measure. The bounded hypothesis implies L² of the
Gaussian probability. Analyticity is at every point of the real space. -/
def GaussianAnalyticity : Prop :=
  ∀ (n : ℕ), 0<n → ∀ (t : ℝ), 0<t → ∀ (F : V n→ℝ),
    MemLp F 2 (density (heat n t)) →
      AnalyticOnNhd ℝ (fun x : V n=>∫ z,F (x+z) ∂density (heat n t)) univ

/-- The actual L² hypothesis of the cited heat-kernel theorem holds
for a bounded measurable function on the normalized Gaussian. -/
theorem driver_input {n : ℕ} {t : ℝ} (ht : 0<t)
    {F : V n→ℝ} (hf : Measurable F) (hb : BoundedFn F) :
    MemLp F 2 (density (heat n t)) := by
  let _ : IsProbabilityMeasure (density (heat n t)) := ⟨(heat_density n ht).2.2⟩
  obtain ⟨C,hC⟩ := hb
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hC x)

theorem heat_even (n : ℕ) (t : ℝ) (z : V n) : heat n t (-z)=heat n t z := by
  rw [heat_formula,heat_formula]
  simp [sqsum]

/-- Identify the actual convolution with the translated expectation
in Driver's theorem. The zero-mean Gaussian is even. -/
theorem conv_gaussian_expectation (n : ℕ) {t : ℝ} (ht : 0<t) (F : V n→ℝ) :
    conv F (heat n t) = fun x=>∫ z,F (x+z) ∂density (heat n t) := by
  funext x
  have H := integral_add_left_eq_self (μ:=volume) (fun z : V n=>F z*heat n t (x-z)) x
  have H' : (fun z : V n=>F (x+z)*heat n t (x-(x+z))) =
      fun z=>heat n t z*F (x+z) := by
    funext z
    rw [show x-(x+z)=-z by abel,heat_even,mul_comm]
  change (∫ z : V n,F z*heat n t (x-z)) =
    ∫ z : V n,F (x+z) ∂(volume.withDensity fun z=>ENNReal.ofReal (heat n t z))
  rw [integral_withDensity_eq_integral_toReal_smul
    (f:=fun z=>ENNReal.ofReal (heat n t z))
    (ENNReal.measurable_ofReal.comp (heat_cont n t).measurable)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (heat_pos n ht _).le,smul_eq_mul]
  rw [← H,H']

theorem conv_analytic (A : GaussianAnalyticity) (n : ℕ) (hn : 0<n)
    {t : ℝ} (ht : 0<t) {F : V n→ℝ} (hF : Measurable F) (hB : BoundedFn F) :
    AnalyticOnNhd ℝ (conv F (heat n t)) univ := by
  rw [conv_gaussian_expectation n ht F]
  exact A n hn t ht F (driver_input ht hF hB)

theorem f_bounded : BoundedFn f := by
  refine ⟨1,fun x=>?_⟩
  rw [abs_of_nonneg (f_nonneg x)]
  classical
  unfold f
  split <;> norm_num

theorem g_is_bounded : BoundedFn g := ⟨1,g_bounded⟩
theorem heat_is_bounded (n : ℕ) {t : ℝ} (ht : 0<t) : BoundedFn (heat n t) :=
  ⟨_,heat_bound n ht⟩

theorem smooth_pair_density {t : ℝ} (ht : 0<t) :
    Measure.map block (density (conv f (heat 4 t))) =
      density (conv g (heat 2 (2*t))) := by
  let _ : IsFiniteMeasure (density f) := ⟨by rw [f_mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure (density (heat 4 t)) :=
    ⟨by rw [(heat_density 4 ht).2.2]; exact ENNReal.one_lt_top⟩
  rw [density_conv f_density (heat_density 4 ht) (heat_is_bounded 4 ht),
    map_block_conv,pair_sum_density,heat_block ht,
    ← density_conv g_density (heat_density 2 (by positivity : 0<2*t))
      (heat_is_bounded 2 (by positivity : 0<2*t))]

def smoothIn (s : ℝ) := conv f (heat 4 (s^2/2))
def smoothOut (s : ℝ) := conv g (heat 2 (s^2))

theorem smooth_pair (s : ℝ) (hs : 0<s) :
    Measure.map block (density (smoothIn s)) = density (smoothOut s) := by
  unfold smoothIn smoothOut
  have h := smooth_pair_density (t:=s^2/2) (by positivity)
  have he : 2*(s^2/2)=s^2 := by ring
  rwa [he] at h

theorem smooth_gap_eventually :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), smoothOut s q < smoothOut s p :=
  (approx g_density g_is_bounded g_cont_q).eventually_lt
    (approx g_density g_is_bounded g_cont_p) gap

/-- Both inputs are known general theorems; no prior on this
counterexample or its strict gap is assumed. The only other premise
here is the ordinary square-majorization inequality, which can be
supplied by the independent proof in Squares.lean. -/
theorem smooth_eventually (MO : SchurConvolution) (A : GaussianAnalyticity)
    (S : SquareMajorization) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0<s ∧
      IsDensity (smoothIn s) ∧ SchurConcave (smoothIn s) ∧
      (∀ x,0<smoothIn s x) ∧ AnalyticOnNhd ℝ (smoothIn s) univ ∧
      IsDensity (smoothOut s) ∧
      Measure.map block (density (smoothIn s)) = density (smoothOut s) ∧
      ¬ HasSchurDensity (density (smoothOut s)) := by
  filter_upwards [self_mem_nhdsWithin,smooth_gap_eventually] with s hs hgap
  have hs' : 0<s := hs
  have ht : 0<s^2/2 := by positivity
  have ht' : 0<s^2 := by positivity
  have hIn := conv_density f_density (heat_density 4 ht) (heat_is_bounded 4 ht)
  have hOut : IsDensity (smoothOut s) := conv_density g_density (heat_density 2 ht') (heat_is_bounded 2 ht')
  have hA : AnalyticOnNhd ℝ (smoothIn s) univ :=
    conv_analytic A 4 (by norm_num) ht f_meas f_bounded
  have hAO : AnalyticOnNhd ℝ (smoothOut s) univ :=
    conv_analytic A 2 (by norm_num) ht' g_meas g_is_bounded
  refine ⟨hs',hIn,MO 4 f _ f_density (heat_density 4 ht) (heat_is_bounded 4 ht)
    f_schur (heat_schur S 4 ht),fun x=>conv_positive f_density (heat_density 4 ht)
      (heat_is_bounded 4 ht) (heat_pos 4 ht) x,hA,hOut,smooth_pair s hs',?_⟩
  exact strict_gap_no_density hOut.1 hOut.2.1
    (hAO p (mem_univ p)).continuousAt (hAO q (mem_univ q)).continuousAt hgap

end BlockSums
