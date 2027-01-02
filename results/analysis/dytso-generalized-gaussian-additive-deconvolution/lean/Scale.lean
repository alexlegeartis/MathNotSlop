import Base
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
noncomputable section
open MeasureTheory Set Filter Topology
namespace DG
def root (p a : ℝ) : ℝ := a ^ (1/p)

theorem root_pos (p : ℝ) {a : ℝ} (ha : 0<a) : 0 < root p a := Real.rpow_pos_of_pos ha _
theorem root_pow {p a : ℝ} (hp : 0<p) (ha : 0<a) : (root p a)^p = a := by
  rw [root,←Real.rpow_mul ha.le,one_div_mul_cancel hp.ne',Real.rpow_one]

theorem w_scale {p a : ℝ} (hp : 0<p) (ha : 0<a) (x : ℝ) :
    w p a x = w p 1 (root p a*x) := by
  unfold w
  rw [abs_mul,abs_of_pos (root_pos p ha),Real.mul_rpow (root_pos p ha).le (abs_nonneg x),root_pow hp ha,one_mul]

theorem F_scale {p a : ℝ} (hp : 0<p) (ha : 0<a) (z : ℂ) :
    F p a z = ((root p a)⁻¹:ℝ) • F p 1 (z/(root p a:ℂ)) := by
  let r := root p a
  have hr : 0<r := root_pos p ha
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let g : ℝ→ℂ := fun x => (w p 1 x:ℂ)*Complex.exp ((z/(r:ℂ))*Complex.I*(x:ℂ))
  have hg : F p a z = ∫ x, g (r*x) := by
    unfold F
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (w p a x:ℂ)*Complex.exp (z*Complex.I*(x:ℂ)) =
        (w p 1 (r*x):ℂ)*Complex.exp ((z/(r:ℂ))*Complex.I*((r*x:ℝ):ℂ))
      rw [w_scale hp ha,Complex.ofReal_mul]
      congr 2
      field_simp [hc]
  rw [hg,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr)]
  rfl

theorem mass_scale {p a : ℝ} (hp : 0<p) (ha : 0<a) :
    mass p a = (root p a)⁻¹*mass p 1 := by
  have H := F_scale hp ha (0:ℂ)
  rw [zero_div,F_zero,F_zero,Complex.real_smul] at H
  exact_mod_cast H

theorem CF_scale {p a : ℝ} (hp : 0<p) (ha : 0<a) (z : ℂ) :
    CF (law p a) z = CF (law p 1) (z/(root p a:ℂ)) := by
  rw [CF_law hp ha,CF_law hp zero_lt_one,F_scale hp ha,mass_scale hp ha,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr (root_pos p ha).ne',
    Complex.ofReal_ne_zero.mpr (mass_pos hp zero_lt_one).ne']
end DG
