import KernelCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace ST
open Set Filter MeasureTheory Polynomial
open scoped ENNReal Topology Polynomial
noncomputable section

def Pg (p : ℝ[X]) (y : ℝ) : ℝ := p.eval y * Real.exp (-(y^2))

def gd (p : ℝ[X]) : ℝ[X] := p.derivative - Polynomial.C (2:ℝ)*X*p

def gp (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | k+1 => gd (gp p k)

theorem Pg_hasDeriv (p : ℝ[X]) (y : ℝ) :
    HasDerivAt (Pg p) (Pg (gd p) y) y := by
  have he := ((hasDerivAt_pow 2 y).neg).exp
  have h := (p.hasDerivAt y).mul he
  change HasDerivAt (Pg p) (p.derivative.eval y*Real.exp (-(y^2)) +
    p.eval y*(Real.exp (-(y^2)) * (-(2*y^(2-1))))) y at h
  have heq : p.derivative.eval y*Real.exp (-(y^2)) +
    p.eval y*(Real.exp (-(y^2)) * (-(2*y^(2-1)))) = Pg (gd p) y := by
    unfold Pg gd
    simp only [eval_sub,eval_mul,eval_C,eval_X]
    norm_num
    ring
  rwa [heq] at h

theorem Pg_derivative (p : ℝ[X]) (k : ℕ) :
    deriv^[k] (Pg p)=Pg (gp p k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    funext y
    exact (Pg_hasDeriv _ y).deriv

theorem Pg_integrable (p : ℝ[X]) : Integrable (Pg p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : Pg (p+q) = fun y=>Pg p y+Pg q y := by
      funext y; simp [Pg,add_mul]
    rw [he]
    exact hp.add hq
  | monomial n a =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (b:=1) (by norm_num) (s:=(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have he : Pg (monomial n a)=fun y=>a*(y^n*Real.exp (-(1*y^2))) := by
      funext y
      simp only [Pg,eval_monomial,one_mul,mul_assoc]
    rw [he]
    simpa only [Real.rpow_natCast,neg_one_mul,one_mul] using h.const_mul a

theorem pow_gauss_decay (n : ℕ) : Tendsto (fun y : ℝ=>y^n*Real.exp (-(y^2))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy using
      mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg (by linarith) _)

theorem Pg_decay (p : ℝ[X]) : Tendsto (Pg p) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : Pg (p+q) = fun y=>Pg p y+Pg q y := by
      funext y; simp [Pg,add_mul]
    rw [he]
    simpa using hp.add hq
  | monomial n a =>
    have he : Pg (monomial n a)=fun y=>a*(y^n*Real.exp (-(y^2))) := by
      funext y; simp [Pg,mul_assoc]
    rw [he]
    simpa using (pow_gauss_decay n).const_mul a

theorem gd_add (p q : ℝ[X]) : gd (p+q)=gd p+gd q := by
  unfold gd
  rw [derivative_add,mul_add]
  ring

theorem gd_C_mul (a : ℝ) (p : ℝ[X]) : gd (Polynomial.C a*p)=Polynomial.C a*gd p := by
  unfold gd
  rw [derivative_mul,derivative_C]
  ring

theorem gp_add (p q : ℝ[X]) (k : ℕ) : gp (p+q) k=gp p k+gp q k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gp,ih,gd_add]

theorem gp_C_mul (a : ℝ) (p : ℝ[X]) (k : ℕ) : gp (Polynomial.C a*p) k=Polynomial.C a*gp p k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gp,ih,gd_C_mul]

theorem gp_gp (p : ℝ[X]) (j k : ℕ) : gp (gp p j) k=gp p (j+k) := by
  induction k with
  | zero => simp [gp]
  | succ k ih => simp [gp,ih,Nat.add_succ]

/-- Physicists' Hermite polynomial via its Rodrigues derivative. -/
def Hp (k : ℕ) : ℝ[X] := Polynomial.C ((-1:ℝ)^k)*gp 1 k

def H (k : ℕ) (x : ℝ) : ℝ := (Hp k).eval x

theorem H_rodrigues (k : ℕ) (x : ℝ) :
    H k x=(-1:ℝ)^k*Real.exp (x^2)*(deriv^[k] (fun y : ℝ=>Real.exp (-(y^2)))) x := by
  have he : (fun y : ℝ=>Real.exp (-(y^2)))=Pg 1 := by funext y; simp [Pg]
  rw [he,Pg_derivative]
  unfold H Hp Pg
  simp only [eval_mul,eval_C]
  have h := Real.exp_add (x^2) (-(x^2))
  rw [add_neg_cancel,Real.exp_zero] at h
  calc
    _ = (-1:ℝ)^k*(gp 1 k).eval x*1 := by ring
    _ = (-1:ℝ)^k*(gp 1 k).eval x*(Real.exp (x^2)*Real.exp (-(x^2))) := by rw [← h]
    _ = _ := by ring

/-- h(y) from the pinned Euler-Maclaurin argument. -/
def hpoly : ℝ[X] := X^5-Polynomial.C 2*X^3
def hd (k : ℕ) (y : ℝ) : ℝ := Pg (gp hpoly k) y

theorem hd_zero (y : ℝ) : hd 0 y=(y^5-2*y^3)*Real.exp (-(y^2)) := by
  simp [hd,gp,hpoly,Pg]
theorem hd_hasDeriv (k : ℕ) (y : ℝ) : HasDerivAt (hd k) (hd (k+1) y) y := Pg_hasDeriv _ _
theorem hd_integrable (k : ℕ) : Integrable (hd k) := Pg_integrable _
theorem hd_decay (k : ℕ) : Tendsto (hd k) atTop (𝓝 0) := Pg_decay _

end
end ST
