import Base
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
open MeasureTheory Set Filter Topology
namespace DG
def r (p : ℝ) : ℝ := p/(p-1)
theorem r_bounds {p : ℝ} (hp : 2<p) : 1<r p ∧ r p<2 := by
  unfold r
  have hh : 0<p-1 := by linarith
  constructor
  · exact (lt_div_iff₀ hh).mpr (by linarith)
  · exact (div_lt_iff₀ hh).mpr (by linarith)

theorem young_bound {p u : ℝ} (hp : 2<p) (hu : 0≤u) (x : ℝ) :
    u*|x| ≤ |x|^p/2+u^(r p) := by
  have hh : p.HolderConjugate (r p) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith : 1<p)).mpr rfl
  have H := Real.young_inequality_of_nonneg (abs_nonneg x) hu hh
  have hA : |x|^p/p ≤ |x|^p/2 := div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    (by norm_num) hp.le
  have hB : u^(r p)/(r p) ≤ u^(r p) := div_le_self (Real.rpow_nonneg hu _) (r_bounds hp).1.le
  linarith only [H,hA,hB,mul_comm u |x|]

theorem exp_bound {p u v : ℝ} (hp : 2<p) (hu : 0≤u) (x : ℝ) (hv : v≤u*|x|) :
    w p 1 x * Real.exp v ≤ (Real.exp (u^(r p))) * w p (1/2) x := by
  unfold w
  rw [←Real.exp_add,←Real.exp_add,one_mul]
  apply Real.exp_le_exp.mpr
  linarith only [young_bound hp hu x,hv]

theorem expw_int {p : ℝ} (hp : 2<p) (v : ℝ) :
    Integrable (fun x : ℝ => w p 1 x * Real.exp (v*x)) volume := by
  have h := (w_int (by linarith : 0<p) (by norm_num : (0:ℝ)<1/2)).const_mul (Real.exp (|v|^(r p)))
  apply h.mono' ((w_cont (by linarith : 0≤p) 1).mul (Real.continuous_exp.comp (continuous_id.const_mul v))).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖w p 1 x * Real.exp (v*x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (w_pos p 1 x).le (Real.exp_pos _).le)]
    exact exp_bound hp (abs_nonneg v) x (by rw [←abs_mul]; exact le_abs_self _)

theorem F_bound_integrand {p : ℝ} (hp : 2<p) (z : ℂ) (x : ℝ) :
    ‖(w p 1 x:ℂ)*Complex.exp (z*Complex.I*(x:ℂ))‖ ≤
    Real.exp (‖z‖^(r p)) * w p (1/2) x := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (w_pos p 1 x),Complex.norm_exp]
  apply exp_bound hp (norm_nonneg _) x
  calc
    (z*Complex.I*(x:ℂ)).re ≤ ‖z*Complex.I*(x:ℂ)‖ := Complex.re_le_norm _
    _ = ‖z‖*|x| := by rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem F_growth {p : ℝ} (hp : 2<p) (z : ℂ) :
    ‖F p 1 z‖ ≤ mass p (1/2) * Real.exp (‖z‖^(r p)) := by
  have h := (w_int (by linarith : 0<p) (by norm_num : (0:ℝ)<1/2)).const_mul (Real.exp (‖z‖^(r p)))
  unfold F
  calc
    ‖∫ x : ℝ, (w p 1 x:ℂ)*Complex.exp (z*Complex.I*(x:ℂ))‖ ≤
        ∫ x : ℝ, Real.exp (‖z‖^(r p)) * w p (1/2) x :=
      norm_integral_le_of_norm_le h (ae_of_all _ (F_bound_integrand hp z))
    _ = _ := by rw [integral_const_mul,mass,mul_comm]
end DG
