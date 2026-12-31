import TrigIdent
import BlaschkeNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Complex.BigOperators
namespace BN
open Complex Finset
open scoped BigOperators

noncomputable def z (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)
noncomputable def w (θ : ℝ) : ℂ := Complex.exp ((-θ:ℝ)*Complex.I)
noncomputable def Q (n : Nat) (a θ : ℝ) : ℂ := z θ^n * S (2*n) a (w θ)

theorem z_norm (θ : ℝ) : ‖z θ‖=1 := Complex.norm_exp_ofReal_mul_I θ
theorem w_norm (θ : ℝ) : ‖w θ‖=1 := Complex.norm_exp_ofReal_mul_I (-θ)

theorem zpow_re (n : Nat) (θ : ℝ) : (z θ^n).re = Real.cos ((n:ℝ)*θ) := by
  unfold z
  rw [← Complex.exp_nat_mul]
  have he : (n:ℂ)*((θ:ℂ)*Complex.I) = (((n:ℝ)*θ:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I_re]

theorem zw_pow (n j : Nat) (θ : ℝ) :
    z θ^n*w θ^(j+1) =
      Complex.exp (((((n:ℝ)-(j:ℝ)-1)*θ:ℝ):ℂ)*Complex.I) := by
  unfold z w
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem zw_pow_re (n j : Nat) (θ : ℝ) :
    (z θ^n*w θ^(j+1)).re=Real.cos (((n:ℝ)-(j:ℝ)-1)*θ) := by
  rw [zw_pow,Complex.exp_ofReal_mul_I_re]

theorem S_expand (m : Nat) (a : ℝ) (u : ℂ) :
    S m a u = (a:ℂ) + ((1-a^2:ℝ):ℂ)*
      ∑ j ∈ Finset.range m, (((-a)^j:ℝ):ℂ)*u^(j+1) := by
  unfold S
  rw [mul_assoc]
  push_cast
  congr 1
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow,pow_succ]
  ring

theorem Q_expand (n : Nat) (a θ : ℝ) :
    Q n a θ = (a:ℂ)*z θ^n+((1-a^2:ℝ):ℂ)*
      ∑ j ∈ Finset.range (2*n), (((-a)^j:ℝ):ℂ)*(z θ^n*w θ^(j+1)) := by
  rw [Q,S_expand,mul_add]
  rw [mul_comm (z θ^n) (a:ℂ)]
  congr 1
  rw [← mul_assoc,mul_comm (z θ^n) _,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem re_real_mul (a : ℝ) (u : ℂ) : ((a:ℂ)*u).re=a*u.re := by simp [Complex.mul_re]

theorem Q_re (n : Nat) (a θ : ℝ) :
    (Q n a θ).re =
      a*(T n).eval (Real.cos θ) + (1-a^2)*
        ∑ j ∈ Finset.range (2*n), (-a)^j*(T (absIndex n j)).eval (Real.cos θ) := by
  rw [Q_expand,Complex.add_re,re_real_mul,re_real_mul,zpow_re,Complex.re_sum,T_cos]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [re_real_mul,zw_pow_re,T_absIndex_cos]

theorem P_cos_Q (n : Nat) (a θ : ℝ) :
    (P n a).eval (Real.cos θ)=(Q n a θ).re/(1+err n a) := by
  rw [P_eval,Q_re]

theorem Q_norm (n : Nat) (a θ : ℝ) (ha : 0≤a) (ha1 : a<1) :
    ‖Q n a θ‖≤1+err n a := by
  unfold Q
  rw [norm_mul,norm_pow,z_norm,one_pow,one_mul]
  exact series_norm_le (2*n) a (w θ) ha ha1 (w_norm θ)

theorem err_nonneg (n : Nat) (a : ℝ) (ha : 0≤a) : 0≤err n a :=
  mul_nonneg (by linarith) (pow_nonneg ha _)

theorem P_norm_le (n : Nat) (a x : ℝ) (ha : 0≤a) (ha1 : a<1) (hx : |x|≤1) :
    |(P n a).eval x|≤1 := by
  let θ := Real.arccos x
  have H := abs_le.mp hx
  have hθ : Real.cos θ=x := Real.cos_arccos H.1 H.2
  have hpos : 0<1+err n a := by linarith [err_nonneg n a ha]
  rw [← hθ,P_cos_Q,abs_div,abs_of_pos hpos]
  apply (div_le_one (by linarith [err_nonneg n a ha])).mpr
  exact le_trans (Complex.abs_re_le_norm _) (Q_norm n a θ ha ha1)

#print axioms P_cos_Q
#print axioms P_norm_le
end BN
