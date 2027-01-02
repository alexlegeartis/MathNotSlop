import Walk
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Filter Finset Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BigOperators Matrix Interval
namespace KNS

def wave (k : ℝ) (i : ℤ) := Complex.exp ((i:ℂ)*(k:ℂ)*Complex.I)

@[simp] theorem wave_zero (k : ℝ) : wave k 0=1 := by simp [wave]
theorem wave_add (k : ℝ) (i j : ℤ) : wave k (i+j)=wave k i*wave k j := by
  rw [wave,wave,wave,←Complex.exp_add]; push_cast; congr 1; ring

theorem wave_adj (k : ℝ) (i : ℤ) : star (wave k i)=wave k (-i) := by
  unfold wave
  rw [show star (Complex.exp ((i:ℂ)*(k:ℂ)*Complex.I))=Complex.exp (star ((i:ℂ)*(k:ℂ)*Complex.I)) from (Complex.exp_conj _).symm]
  simp [mul_neg,neg_mul]

def evalAt (k : ℝ) (i : ℤ) : Mat→+Mat where
  toFun := fun A=>wave k i • A
  map_zero' := by simp
  map_add' A B := smul_add _ _ _

def eval (k : ℝ) : Laurent→+Mat :=
  (Finsupp.liftAddHom (evalAt k)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] theorem eval_single (k : ℝ) (i : ℤ) (A : Mat) : eval k (single i A)=wave k i • A := by
  change Finsupp.liftAddHom (evalAt k) (Finsupp.single i A)=_
  rw [Finsupp.liftAddHom_apply_single]; rfl

@[simp] theorem eval_one (k : ℝ) : eval k (1:Laurent)=1 := by rw [←single_one,eval_single,wave_zero,one_smul]
@[simp] theorem eval_emb (k : ℝ) (A : Mat) : eval k (emb A)=A := by simp [emb]

theorem eval_mul (k : ℝ) (a b : Laurent) : eval k (a*b)=eval k a*eval k b := by
  induction a using laurent_induction with
  | hz => simp
  | ha a c ha hc => simp [add_mul,ha,hc]
  | hs i A =>
    induction b using laurent_induction with
    | hz => simp
    | ha b c hb hc => simp [mul_add,hb,hc]
    | hs j B => simp [wave_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (wave k i) (wave k j)]

theorem eval_adj (k : ℝ) (f : Laurent) : eval k (adj f)=(eval k f)ᴴ := by
  induction f using laurent_induction with
  | hz => simp
  | ha a b ha hb => simp [ha,hb,Matrix.conjTranspose_add]
  | hs i A => rw [adj_single,eval_single,eval_single,Matrix.conjTranspose_smul,wave_adj]

theorem eval_pow (k : ℝ) (f : Laurent) (n : ℕ) : eval k (f^n)=(eval k f)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,eval_mul,ih,pow_succ]

def Uk (C : Coin) (k : ℝ) : Mat := eval k (U C)

theorem Uk_formula (C : Coin) (k : ℝ) : Uk C k=(wave k (-1) • P+wave k 1 • Q)*C.C := by
  simp [Uk,U,shift,eval_mul]
@[simp] theorem Uk_left (C : Coin) (k : ℝ) : (Uk C k)ᴴ*Uk C k=1 := by
  rw [Uk,←eval_adj,←eval_mul,left_U,eval_one]
@[simp] theorem Uk_right (C : Coin) (k : ℝ) : Uk C k*(Uk C k)ᴴ=1 := by
  rw [Uk,←eval_adj,←eval_mul,right_U,eval_one]

theorem Uk_V (C : Coin) (k : ℝ) : Uk C k*V C*(Uk C k)ᴴ=Z := by
  have h := congrArg (eval k) (U_V C)
  simpa only [eval_mul,eval_emb,eval_adj,Uk] using h

def avC (f : ℝ→ℂ) : ℂ := (∫ k in (0:ℝ)..2*Real.pi,f k)/(2*Real.pi:ℝ)

def avR (f : ℝ→ℝ) : ℝ := (∫ k in (0:ℝ)..2*Real.pi,f k)/(2*Real.pi)

theorem wave_cont (j : ℤ) : Continuous (fun k : ℝ=>wave k j) := by
  unfold wave; fun_prop

theorem eval_sum (k : ℝ) (f : Laurent) : eval k f=∑ j∈f.coeff.support,wave k j • f.coeff j := rfl

theorem trace_eval (k : ℝ) (f : Laurent) : Matrix.trace (eval k f)=
    ∑ j∈f.coeff.support,wave k j*Matrix.trace (coeff f j) := by
  rw [eval_sum,Matrix.trace_sum]
  apply sum_congr rfl
  intro j hj
  rw [Matrix.trace_smul,smul_eq_mul]

theorem trace_eval_cont (f : Laurent) : Continuous (fun k=>Matrix.trace (eval k f)) := by
  simp_rw [trace_eval]
  exact continuous_finset_sum _ (fun j _=>(wave_cont j).mul continuous_const)

theorem integral_wave (j : ℤ) : (∫ k in (0:ℝ)..2*Real.pi,wave k j)=if j=0 then (2*Real.pi:ℝ) else 0 := by
  by_cases hj : j=0
  · subst j; simp
  · have hJ : (j:ℂ)*Complex.I≠0 := mul_ne_zero (by exact_mod_cast hj) Complex.I_ne_zero
    have H : (fun k : ℝ=>wave k j)=(fun k : ℝ=>Complex.exp (((j:ℂ)*Complex.I)*k)) := by funext k; unfold wave; congr 1; ring
    rw [H,integral_exp_mul_complex hJ,if_neg hj]
    have he : Complex.exp (((j:ℂ)*Complex.I)*(↑(2*Real.pi):ℂ))=1 := by
      push_cast
      rw [show (j:ℂ)*Complex.I*(2*(Real.pi:ℂ))=(j:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [he]; simp

theorem pi_ne : (2*(Real.pi:ℂ))≠0 := by exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)

theorem av_trace (f : Laurent) : avC (fun k=>Matrix.trace (eval k f))=tr f := by
  unfold avC
  simp_rw [trace_eval]
  have hI (j : ℤ) (hj : j∈f.coeff.support) : IntervalIntegrable (fun k : ℝ=>wave k j*Matrix.trace (coeff f j)) volume 0 (2*Real.pi) :=
    ((wave_cont j).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hI,tr_eq]
  simp_rw [intervalIntegral.integral_mul_const,integral_wave]
  by_cases h : 0∈f.coeff.support
  · rw [sum_eq_single_of_mem 0 h (fun j hj hne=>by simp [hne]),if_pos rfl]
    push_cast; field_simp [pi_ne]
  · have hs : ∑ j∈f.coeff.support,((↑(if j=0 then 2*Real.pi else 0)):ℂ)*Matrix.trace (coeff f j)=0 :=
      sum_eq_zero (fun j hj=>by have hn : j≠0 := fun he=>h (he ▸ hj); simp [hn])
    rw [hs,zero_div,show coeff f 0=0 from Finsupp.notMem_support_iff.mp h]; simp

theorem av_re (f : ℝ→ℂ) (hf : IntervalIntegrable f volume 0 (2*Real.pi)) : (avC f).re=avR (fun k=>(f k).re) := by
  unfold avC avR
  rw [Complex.div_ofReal_re]
  congr 1
  have hp : (0:ℝ)≤2*Real.pi := by positivity
  rw [intervalIntegral.integral_of_le hp,intervalIntegral.integral_of_le hp]
  exact (integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).1 hf)).symm

end KNS
