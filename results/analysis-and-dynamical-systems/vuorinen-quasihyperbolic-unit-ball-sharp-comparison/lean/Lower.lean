import Segment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace QHyp
open Set MeasureTheory Filter
open scoped Topology Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem inv_integral_add {d T : ℝ} (hd : 0<d) (hT : 0≤T) :
    (∫ s in 0..T, (d+s)⁻¹) = Real.log (1+T/d) := by
  rw [intervalIntegral.integral_comp_add_left (fun s : ℝ => s⁻¹) d,add_zero,
    integral_inv_of_pos hd (by linarith)]
  congr 1; field_simp [hd.ne'] <;> ring
theorem cost_lower {δ : E→ℝ} {x y : E} (p : Path δ x y) (hc : Continuous δ)
    (hl : ∀ a b : E, δ a≤δ b+‖a-b‖) : Real.log (1+‖x-y‖/δ x)≤cost p := by
  have hd := p.left_pos
  have HI : IntervalIntegrable (fun s : ℝ => (δ x+s)⁻¹) volume 0 p.T :=
    (show ContinuousOn (fun s : ℝ => δ x+s) (Icc 0 p.T) from
      (continuous_const.add continuous_id).continuousOn).inv₀
      (fun s hs => (show 0<δ x+s by linarith [hs.1]).ne') |>.intervalIntegrable_of_Icc p.hT
  calc
    _ ≤ Real.log (1+p.T/δ x) := Real.strictMonoOn_log.monotoneOn
      (show 1+‖x-y‖/δ x∈Ioi (0:ℝ) by
        change 0<1+‖x-y‖/δ x; positivity)
      (show 1+p.T/δ x∈Ioi (0:ℝ) by
        change 0<1+p.T/δ x; linarith [div_nonneg p.hT hd.le])
      (by linarith [div_le_div_of_nonneg_right p.dist_le_T hd.le])
    _ = ∫ s in 0..p.T, (δ x+s)⁻¹ := (inv_integral_add hd p.hT).symm
    _ ≤ _ := intervalIntegral.integral_mono_on p.hT HI (cost_integrable p hc) (by
      intro s hs
      have H := p.lip.dist_le_mul s hs 0 (show 0∈Icc 0 p.T from ⟨le_rfl,p.hT⟩)
      simp [p.start,dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg hs.1] at H
      have hh := hl (p.γ s) x
      exact (inv_le_inv₀ (by linarith [hs.1]) (p.inside s hs)).mpr (by linarith))
theorem left_lower {δ : E→ℝ} {x y : E} (p : Path δ x y) (hc : Continuous δ)
    (hl : ∀ a b : E, δ a≤δ b+‖a-b‖) : Real.log (1+‖x-y‖/δ x)≤k δ x y :=
  le_k p (fun q => cost_lower q hc hl)
theorem j_lower {δ : E→ℝ} {x y : E} (p : Path δ x y) (hc : Continuous δ)
    (hl : ∀ a b : E, δ a≤δ b+‖a-b‖) :
    Real.log (1+‖x-y‖/min (δ x) (δ y))≤k δ x y := by
  rcases le_total (δ x) (δ y) with H|H
  · rw [min_eq_left H]; exact left_lower p hc hl
  · rw [min_eq_right H,k_symm p,norm_sub_rev]; exact left_lower p.reverse hc hl
def Path.widen {δ ε : E→ℝ} {x y : E} (p : Path δ x y) (H : ∀ z, 0<δ z → δ z≤ε z) : Path ε x y where
  T := p.T
  γ := p.γ
  hT := p.hT
  start := p.start
  finish := p.finish
  lip := p.lip
  inside := fun s hs => (p.inside s hs).trans_le (H _ (p.inside s hs))
theorem k_domain_mono {δ ε : E→ℝ} {x y : E} (p : Path δ x y) (hc : Continuous δ)
    (he : Continuous ε) (H : ∀ z, 0<δ z → δ z≤ε z) : k ε x y≤k δ x y := by
  apply le_k p
  intro q
  apply (k_le (q.widen H)).trans
  exact intervalIntegral.integral_mono_on q.hT (cost_integrable (q.widen H) he)
    (cost_integrable q hc) (fun s hs => (inv_le_inv₀ ((q.widen H).inside s hs)
      (q.inside s hs)).mpr (H _ (q.inside s hs)))
end QHyp
