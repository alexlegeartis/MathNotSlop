import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Real
namespace BKV

theorem scalar_gap {x y : ℝ} (h : (0 < x ∧ 0 < y) ∨ (x = 0 ∧ y = 0)) :
    0 ≤ (y-x)-(x*log y-x*log x) ∧ ((y-x)-(x*log y-x*log x) = 0 → x = y) := by
  rcases h with ⟨hx,hy⟩ | ⟨rfl,rfl⟩
  · have hp := div_pos hy hx
    have e : x*(y/x-1) = y-x := by field_simp
    have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hx.le
    rw [log_div hy.ne' hx.ne', e] at h1
    refine ⟨by linarith, ?_⟩
    intro he
    by_contra hn
    have ne : y/x ≠ 1 := fun hh => hn ((div_eq_one_iff_eq hx.ne').mp hh).symm
    have h2 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos hp ne) hx
    rw [log_div hy.ne' hx.ne', e] at h2
    linarith
  · simp

theorem gibbs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hs : ∀ᵐ x ∂μ, (0 < f x ∧ 0 < g x) ∨ (f x = 0 ∧ g x = 0))
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hm : (∫ x, f x ∂μ) = ∫ x, g x ∂μ)
    (hff : Integrable (fun x => f x * Real.log (f x)) μ)
    (hfg : Integrable (fun x => f x * Real.log (g x)) μ) :
    (∫ x, f x * Real.log (g x) ∂μ) ≤ (∫ x, f x * Real.log (f x) ∂μ) ∧
    ((∫ x, f x * Real.log (g x) ∂μ) = (∫ x, f x * Real.log (f x) ∂μ) →
      μ.withDensity (fun x => ENNReal.ofReal (f x)) =
      μ.withDensity (fun x => ENNReal.ofReal (g x))) := by
  let D := fun x => (g x-f x)-(f x*Real.log (g x)-f x*Real.log (f x))
  have hi : Integrable D μ := (hg.sub hf).sub (hfg.sub hff)
  have hn : 0 ≤ᵐ[μ] D := hs.mono fun _ h => (scalar_gap h).1
  have he : (∫ x, D x ∂μ) = (∫ x, f x*Real.log (f x) ∂μ) -
      (∫ x, f x*Real.log (g x) ∂μ) := by
    change (∫ x, (g-f) x - ((fun x => f x*Real.log (g x))-(fun x => f x*Real.log (f x))) x ∂μ) = _
    rw [integral_sub (hg.sub hf) (hfg.sub hff)]
    simp only [Pi.sub_apply]
    rw [integral_sub hg hf, integral_sub hfg hff, hm]
    ring
  constructor
  · exact sub_nonneg.mp (he ▸ (integral_nonneg_of_ae hn : 0 ≤ ∫ x, D x ∂μ))
  · intro eq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (he.trans (sub_eq_zero.mpr eq.symm))
    apply withDensity_congr_ae
    filter_upwards [hs,hz] with x hx hzero
    exact congrArg ENNReal.ofReal ((scalar_gap hx).2 hzero)
end BKV
