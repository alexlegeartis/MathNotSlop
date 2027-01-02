import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace DG
def w (p a x : ℝ) : ℝ := Real.exp (- (a * |x|^p))
def mass (p a : ℝ) : ℝ := ∫ x, w p a x

theorem w_pos (p a x : ℝ) : 0 < w p a x := Real.exp_pos _
theorem w_even (p a x : ℝ) : w p a (-x) = w p a x := by simp [w]
theorem w_cont {p : ℝ} (hp : 0 ≤ p) (a : ℝ) : Continuous (w p a) := by
  unfold w
  exact Real.continuous_exp.comp (((continuous_abs.rpow_const (fun _ => Or.inr hp)).const_mul a).neg)

theorem w_int {p a : ℝ} (hp : 0<p) (ha : 0<a) : Integrable (w p a) volume := by
  have H : ∫ x in Ioi (0:ℝ), w p a x =
      a ^ (-1/p) * Real.Gamma (1/p+1) := by
    rw [← integral_exp_neg_mul_rpow hp ha]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    rw [w,abs_of_pos hx]
    congr 1 <;> ring
  have hpos : 0 < ∫ x in Ioi (0:ℝ), w p a x := by
    rw [H]
    exact mul_pos (Real.rpow_pos_of_pos ha _) (Real.Gamma_pos_of_pos (by positivity))
  have hi : IntegrableOn (w p a) (Ioi (0:ℝ)) volume := by
    by_contra hn
    rw [integral_undef hn] at hpos
    exact (lt_irrefl _ hpos)
  have hn := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg (volume : Measure ℝ))
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hi
  have hj : IntegrableOn (w p a) (Iio (0:ℝ)) volume := by
    have hs : Neg.neg ⁻¹' Ioi (0:ℝ) = Iio 0 := by ext x; simp [Set.mem_Ioi,Set.mem_Iio]
    rw [hs] at hn
    simpa only [Function.comp_def,w_even] using hn
  have hk : IntegrableOn (w p a) (Iic (0:ℝ)) volume := by
    rw [← Iio_union_right,integrableOn_union]
    exact ⟨hj,integrableOn_singleton (hx := by simp)⟩
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  exact ⟨hk,hi⟩

theorem mass_pos {p a : ℝ} (hp : 0<p) (ha : 0<a) : 0 < mass p a := by
  unfold mass
  exact integral_pos_of_integrable_nonneg_nonzero (w_cont hp.le a) (w_int hp ha)
    (fun x => (w_pos p a x).le) (w_pos p a 0).ne'

def den (p a : ℝ) (x : ℝ) : ℝ := w p a x / mass p a
def law (p a : ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (den p a x))

theorem den_pos {p a : ℝ} (hp : 0<p) (ha : 0<a) (x : ℝ) : 0 < den p a x :=
  div_pos (w_pos _ _ _) (mass_pos hp ha)
theorem den_cont {p : ℝ} (hp : 0 ≤ p) (a : ℝ) : Continuous (den p a) :=
  (w_cont hp a).div_const _
theorem den_int {p a : ℝ} (hp : 0<p) (ha : 0<a) : Integrable (den p a) volume := (w_int hp ha).div_const _
theorem den_mass {p a : ℝ} (hp : 0<p) (ha : 0<a) : ∫ x, den p a x = 1 := by
  unfold den
  rw [integral_div]
  change mass p a / mass p a = 1
  exact div_self (mass_pos hp ha).ne'
theorem law_prob {p a : ℝ} (hp : 0<p) (ha : 0<a) : IsProbabilityMeasure (law p a) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (den_int hp ha) (ae_of_all _ fun x => (den_pos hp ha x).le),
    den_mass hp ha,ENNReal.ofReal_one]

theorem law_integral {p a : ℝ} (hp : 0<p) (ha : 0<a) (g : ℝ → ℂ) :
    ∫ x, g x ∂law p a = ∫ x, (den p a x : ℂ)*g x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (ENNReal.ofReal (den p a x)).toReal • g x = (den p a x:ℂ)*g x
      rw [ENNReal.toReal_ofReal (den_pos hp ha x).le,Complex.real_smul]
  · exact (den_cont hp.le a).measurable.ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

def F (p a : ℝ) (z : ℂ) : ℂ := ∫ x : ℝ, (w p a x : ℂ)*Complex.exp (z * Complex.I * (x:ℂ))
def CF (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ x : ℝ, Complex.exp (z * Complex.I * (x:ℂ)) ∂μ

theorem CF_law {p a : ℝ} (hp : 0<p) (ha : 0<a) (z : ℂ) :
    CF (law p a) z = F p a z / (mass p a : ℂ) := by
  rw [CF,law_integral hp ha,F,← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [den,Complex.ofReal_div]; ring

theorem F_zero (p a : ℝ) : F p a 0 = (mass p a : ℂ) := by
  simp only [F,mass,zero_mul,Complex.exp_zero,mul_one]
  exact integral_complex_ofReal

theorem F_zero_ne {p a : ℝ} (hp : 0<p) (ha : 0<a) : F p a 0 ≠ 0 := by
  rw [F_zero]; exact Complex.ofReal_ne_zero.mpr (mass_pos hp ha).ne'

end DG
