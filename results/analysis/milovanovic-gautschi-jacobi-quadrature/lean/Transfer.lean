import GaussResolvent
import Signed
import NormPos
open MeasureTheory Set Filter Polynomial
namespace JacobiQuad
noncomputable section

/-- Strict Gaussian-resolvent positivity transferred to the beta tilt, including u=1. -/
theorem power_positive {μ : Measure ℝ} (D : IntervalMeasure μ) {s : Finset ℝ}
    (G : Gauss μ s) (hs : 0<s.card) (hS : ∀ v∈s, v∈Ioo (0:ℝ) 1)
    {F : ℝ[X]} (hm : F.Monic) (hd : F.natDegree=2*s.card)
    (hF : ∀ v∈s, F.eval v=0)
    (hOut : ∀ z, z<0 ∨ 1<z → 0<F.eval z)
    {u : ℝ} (hu : 0<u) (hu' : u≤1)
    (hi : Integrable (fun x => F.eval x*(h x)^(u-1)) μ) :
    0<∫ x, F.eval x*(h x)^(u-1) ∂μ := by
  rcases hu'.eq_or_lt with he|hl
  · rw [he,sub_self]
    simpa using monic_gauss_positive D G hs hm hd hF
  · letI := D.finite
    exact StieltjesScale.signed μ F.eval h (u-1) F.continuous.measurable h_meas
      (D.ae01.mono fun _ hx=>h_pos hx) (StieltjesScale.norm_pos (by linarith) (by linarith)) hi
      (fun r hr=>quadratic_res_positive D G hs hS hd.le hF hOut hr)

lemma aug_power {μ : Measure ℝ} (D : IntervalMeasure μ) (s : Finset ℝ) (v u : ℝ) :
    (fun x => (aug s v).eval x*(h x)^(u-1)) =ᵐ[μ]
      (fun x => -((cardP s v).eval x*(h x)^u)) := by
  filter_upwards [D.ae01] with x hx
  rw [aug_eval, show x*(x-1)= -h x by unfold h; ring]
  have H := Real.rpow_add (h_pos hx) (1:ℝ) (u-1)
  rw [show (1:ℝ)+(u-1)=u by ring,Real.rpow_one] at H
  rw [H]
  ring

end
end JacobiQuad
