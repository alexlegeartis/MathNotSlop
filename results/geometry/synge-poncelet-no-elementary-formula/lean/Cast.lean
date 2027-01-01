import Dynamics
import Series
namespace Synge

lemma ph_cast (z : ℝ) (n : ℕ) :
    (ph z n : ℂ) = theta + t^n*(z:ℂ) := by
  unfold ph tr theta t
  push_cast <;> rfl

lemma ps_cast (z : ℝ) : (PS (ph z 0) : ℂ) = P z := by
  unfold PS P
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_sin,Complex.ofReal_cos,ph_cast,pow_zero,one_mul]
  norm_num

lemma g_cast (z : ℝ) (n : ℕ) :
    ((uu (ph z n) : ℂ) / (PS (ph z n) : ℂ)) = g (t^n*(z:ℂ)) := by
  unfold uu PS g
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_pow,Complex.ofReal_sin,Complex.ofReal_cos,ph_cast]

lemma inc_cast (z : ℝ) (n : ℕ) :
    (inc z n : ℂ) = P z * (t^n * g (t^n*(z:ℂ))) := by
  rw [← g_cast,← ps_cast]
  unfold inc rad
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show t = (-1:ℂ)*(1/2) by unfold t; ring, mul_pow]
  ring

lemma lim_cast (z : ℝ) : (Synge.lim z : ℂ) = Xgerm z := by
  unfold Synge.lim Xgerm S normalSum
  rw [Complex.ofReal_tsum,← tsum_mul_left]
  exact tsum_congr (inc_cast z)
end Synge
