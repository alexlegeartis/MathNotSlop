import Fourier
import RealCoin
import Rotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
open Filter Finset Matrix MeasureTheory Set Real
open scoped Classical ComplexConjugate BigOperators Matrix Interval
namespace KNS

theorem K_increment (C : Coin) (n : ℕ) :
    K C (n+1)=K C n+adj ((U C)^n)*emb (V C)*(U C)^n := by
  unfold K
  rw [pow_succ',adj_mul,deriv_mul,mul_add]
  calc
    adj (U C^n)*adj (U C)*(deriv (U C)*U C^n)+adj (U C^n)*adj (U C)*(U C*deriv (U C^n)) =
      adj (U C^n)*(adj (U C)*U C)*deriv (U C^n)+adj (U C^n)*(adj (U C)*deriv (U C))*U C^n := by noncomm_ring
    _ = _ := by rw [left_U,U_deriv,mul_one]

def corr (C : Coin) (j : ℕ) (k : ℝ) : ℝ := corrMat (V C) (Uk C k) j

theorem corr_eq (C : Coin) (j : ℕ) (k : ℝ) :
    corr C j k = (Matrix.trace (eval k (emb (V C)*adj ((U C)^j)*emb (V C)*(U C)^j))).re/2 := by
  unfold corr corrMat Uk
  simp only [eval_mul,eval_emb,eval_adj,eval_pow]

theorem corr_cont (C : Coin) (j : ℕ) : Continuous (corr C j) := by
  rw [show corr C j=(fun k=>(Matrix.trace (eval k (emb (V C)*adj ((U C)^j)*emb (V C)*(U C)^j))).re/2) from funext (corr_eq C j)]
  exact (Complex.continuous_re.comp (trace_eval_cont _)).div_const _

theorem B_step (C : Coin) (j : ℕ) : B C (j+1)=B C j+avR (corr C j) := by
  unfold B
  rw [K_increment,mul_add,map_add,Complex.add_re]
  have he : avR (corr C j)=(tr (emb (V C)*adj (U C^j)*emb (V C)*U C^j)).re/2 := by
    let L := emb (V C)*adj (U C^j)*emb (V C)*U C^j
    have H := av_trace L
    rw [←H,av_re _ ((trace_eval_cont L).intervalIntegrable _ _)]
    unfold avR
    simp_rw [corr_eq]
    rw [intervalIntegral.integral_div]
    dsimp [L]
    ring
  rw [he]
  simp only [mul_assoc]
  ring

theorem B_sum (C : Coin) (n : ℕ) : B C n=∑ j∈range n,avR (corr C j) := by
  induction n with
  | zero => simp [B,K_zero]
  | succ n ih => rw [B_step,ih,sum_range_succ]

theorem corr_one (C : Coin) (k : ℝ) : corr C 1 k=(Matrix.trace (Z*V C)).re/2 := by
  unfold corr corrMat; rw [pow_one]
  have h : Matrix.trace (V C*(Uk C k)ᴴ*V C*Uk C k)=Matrix.trace (Z*V C) := by
    rw [Matrix.trace_mul_comm (V C*(Uk C k)ᴴ*V C) (Uk C k)]
    calc
      Matrix.trace (Uk C k*(V C*(Uk C k)ᴴ*V C))=Matrix.trace ((Uk C k*V C*(Uk C k)ᴴ)*V C) := congrArg Matrix.trace (by simp only [mul_assoc])
      _=_ := by rw [Uk_V]
  rw [h]

theorem corr_one_real (r s : ℝ) (h : r^2+s^2=1) (k : ℝ) : corr (realCoin r s h) 1 k=2*r^2-1 := by
  rw [corr_one,V_realCoin, mul_add,Matrix.mul_smul,Matrix.mul_smul,Z_sq]
  simp [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Z,X,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace,Complex.mul_re]
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem corr_phase (V M : Mat) (g : ℂ) (hg : star g*g=1) (j : ℕ) : corrMat V (g • M) j=corrMat V M j := by
  have hpow : (g • M)^j=g^j • M^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,ih,pow_succ,pow_succ,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  unfold corrMat
  rw [hpow,Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,star_pow]
  have hg1 : g*star g=1 := (mul_comm _ _).trans hg
  rw [←mul_pow,hg1,one_pow,one_smul]

def theta (r k : ℝ) : ℝ := Real.arccos (r*sin k)

theorem theta_cos {r : ℝ} (hr : 0≤r) (hr1 : r<1) (k : ℝ) : cos (theta r k)=r*sin k := by
  unfold theta
  have h := abs_mul r (sin k)
  rw [abs_of_nonneg hr] at h
  have hk : |r*sin k|≤r := by rw [h]; exact mul_le_of_le_one_right hr (abs_sin_le_one _)
  exact Real.cos_arccos (by linarith [neg_abs_le (r*sin k)]) (by linarith [le_abs_self (r*sin k)])

theorem theta_sin_sq {r : ℝ} (hr : 0≤r) (hr1 : r<1) (k : ℝ) : sin (theta r k)^2=1-r^2*(sin k)^2 := by
  have h := sin_sq_add_cos_sq (theta r k)
  rw [theta_cos hr hr1] at h
  nlinarith

theorem theta_sin_ne {r : ℝ} (hr : 0≤r) (hr1 : r<1) (k : ℝ) : sin (theta r k)≠0 := by
  have hs := theta_sin_sq hr hr1 k
  have hb : (sin k)^2≤1 := (sq_le_one_iff_abs_le_one _).2 (abs_sin_le_one _)
  have hrp : r^2<1 := by nlinarith
  intro h; rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hs
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg r)]

theorem M_real_add_adj (r s : ℝ) (h : r^2+s^2=1) (k : ℝ) :
    Complex.I • Uk (realCoin r s h) k+(Complex.I • Uk (realCoin r s h) k)ᴴ=
      (2*((r*sin k:ℝ):ℂ)) • (1:Mat) := by
  rw [Uk_formula,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_add]
  have he1 : wave k 1=((cos k:ℝ):ℂ)+((sin k:ℝ):ℂ)*Complex.I := by simpa [wave] using Complex.exp_mul_I k
  have he0 : wave k (-1)=((cos k:ℝ):ℂ)-((sin k:ℝ):ℂ)*Complex.I := by
    rw [←wave_adj k 1,he1]; simp [sub_eq_add_neg,mul_neg,←Complex.ofReal_cos,←Complex.ofReal_sin]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [he1,he0,P,Q,realCoin,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Fin.sum_univ_two,Matrix.one_apply,←Complex.ofReal_cos,←Complex.ofReal_sin] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem corr_real_formula (r s : ℝ) (h : r^2+s^2=1) (hr : 0≤r) (hr1 : r<1) (j : ℕ) (k : ℝ) :
    corr (realCoin r s h) j k=1-(2*s^2/(1-r^2*(sin k)^2))*sin ((j:ℝ)*theta r k)^2 := by
  let C := realCoin r s h
  let M := Complex.I • Uk C k
  have hM : Mᴴ*M=1 := by
    dsimp [M]; rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Uk_left]; simp [Complex.I_sq]
  have hs := theta_sin_ne hr hr1 k
  have hS : M+Mᴴ=(2*((cos (theta r k):ℝ):ℂ)) • (1:Mat) := by
    rw [theta_cos hr hr1]; exact M_real_add_adj r s h k
  obtain ⟨J,hJ,hJ2,hJm⟩ := rot_repr M (theta r k) hs hM hS
  have ep (i : ℕ) : corrMat (V C) M i=corr C i k :=
    corr_phase (V C) (Uk C k) Complex.I (by simp [Complex.I_sq]) i
  have H := rot_corr (V C) J (V_sq C) hJ hJ2 (theta r k) hs j
  rw [←hJm,ep,ep,corr_one_real,theta_sin_sq hr hr1] at H
  change corr C j k=_ at H
  have he : 2*r^2-1-1= -(2*s^2) := by linarith
  rw [he] at H
  convert H using 1 <;> ring
end KNS
