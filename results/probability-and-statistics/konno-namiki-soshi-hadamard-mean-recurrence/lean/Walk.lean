import Algebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix
namespace KNS

def P : Mat := !![1,0;0,0]
def Q : Mat := !![0,0;0,1]
def Z : Mat := !![1,0;0,-1]
def X : Mat := !![0,1;1,0]

@[simp] theorem P_adj : Pᴴ=P := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
@[simp] theorem Q_adj : Qᴴ=Q := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
@[simp] theorem Z_adj : Zᴴ=Z := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
@[simp] theorem P_mul : P*P=P := by ext i j; fin_cases i <;> fin_cases j <;> simp [P,Matrix.mul_apply,Fin.sum_univ_two]
@[simp] theorem Q_mul : Q*Q=Q := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q,Matrix.mul_apply,Fin.sum_univ_two]
@[simp] theorem PQ : P*Q=0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two]
@[simp] theorem QP : Q*P=0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two]
theorem P_add_Q : P+Q=1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.one_apply]
theorem P_sub_Q : P-Q=Z := by ext i j; fin_cases i <;> fin_cases j <;> simp [P,Q,Z]
@[simp] theorem Z_sq : Z*Z=1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
@[simp] theorem Z_trace : Matrix.trace Z=0 := by simp [Matrix.trace,Z,Fin.sum_univ_two]

def emb (A : Mat) : Laurent := single 0 A
@[simp] theorem emb_mul (A B : Mat) : emb A*emb B=emb (A*B) := by simp [emb]
@[simp] theorem emb_adj (A : Mat) : adj (emb A)=emb Aᴴ := by simp [emb]
@[simp] theorem emb_deriv (A : Mat) : deriv (emb A)=0 := by simp [emb]
@[simp] theorem emb_one : emb (1:Mat)=1 := rfl
@[simp] theorem emb_zero : emb (0:Mat)=0 := AddMonoidAlgebra.single_zero _
@[simp] theorem emb_add (A B : Mat) : emb (A+B)=emb A+emb B := AddMonoidAlgebra.single_add _ _ _
@[simp] theorem emb_sub (A B : Mat) : emb (A-B)=emb A-emb B := map_sub (singAdd 0) A B
@[simp] theorem tr_emb (A : Mat) : tr (emb A)=Matrix.trace A := by rw [tr_eq,emb,coeff_single_same]

def shift : Laurent := single (-1) P+single 1 Q

theorem shift_adj : adj shift=single 1 P+single (-1) Q := by simp [shift]

theorem shift_left : adj shift*shift=1 := by
  rw [shift_adj,shift,add_mul,mul_add,mul_add]
  simp only [single_mul,Int.reduceNeg,Int.reduceAdd,P_mul,Q_mul,PQ,QP,AddMonoidAlgebra.single_zero,zero_add,add_zero]
  change emb P+emb Q=1
  rw [←emb_add,P_add_Q,emb_one]

theorem shift_right : shift*adj shift=1 := by
  rw [shift_adj,shift,add_mul,mul_add,mul_add]
  simp only [single_mul,Int.reduceNeg,Int.reduceAdd,P_mul,Q_mul,PQ,QP,AddMonoidAlgebra.single_zero,zero_add,add_zero]
  change emb P+emb Q=1
  rw [←emb_add,P_add_Q,emb_one]

theorem shift_deriv : deriv shift=single (-1) P-single 1 Q := by
  have h : single 1 (-Q)=-single 1 Q := map_neg (singAdd 1) Q
  simp [shift,h,sub_eq_add_neg]

theorem shift_left_deriv : adj shift*deriv shift=emb Z := by
  rw [shift_adj,shift_deriv,add_mul,mul_sub,mul_sub]
  simp [AddMonoidAlgebra.single_zero]
  change emb P + -emb Q=emb Z
  rw [←sub_eq_add_neg,←emb_sub,P_sub_Q]

theorem shift_Z_commute : shift*emb Z=emb Z*shift := by
  have hP : P*Z=Z*P := by rw [←P_sub_Q]; simp [mul_sub,sub_mul]
  have hQ : Q*Z=Z*Q := by rw [←P_sub_Q]; simp [mul_sub,sub_mul]
  simp [shift,emb,add_mul,mul_add,hP,hQ]

structure Coin where
  C : Mat
  left : Cᴴ*C=1
  right : C*Cᴴ=1

def U (C : Coin) : Laurent := shift*emb C.C
def V (C : Coin) : Mat := C.Cᴴ*Z*C.C

theorem left_U (C : Coin) : adj (U C)*U C=1 := by
  rw [U,adj_mul,emb_adj]
  calc
    emb C.Cᴴ*adj shift*(shift*emb C.C)=emb C.Cᴴ*(adj shift*shift)*emb C.C := by noncomm_ring
    _=1 := by rw [shift_left]; simp [C.left]

theorem right_U (C : Coin) : U C*adj (U C)=1 := by
  rw [U,adj_mul,emb_adj]
  calc
    shift*emb C.C*(emb C.Cᴴ*adj shift)=shift*(emb C.C*emb C.Cᴴ)*adj shift := by noncomm_ring
    _=1 := by simp [C.right,shift_right]

theorem U_deriv (C : Coin) : adj (U C)*deriv (U C)=emb (V C) := by
  rw [U,adj_mul,emb_adj,deriv_mul,emb_deriv,mul_zero,add_zero]
  calc
    emb C.Cᴴ*adj shift*(deriv shift*emb C.C)=emb C.Cᴴ*(adj shift*deriv shift)*emb C.C := by noncomm_ring
    _=emb (V C) := by rw [shift_left_deriv]; simp [V]

theorem V_sq (C : Coin) : V C*V C=1 := by
  unfold V
  calc
    C.Cᴴ*Z*C.C*(C.Cᴴ*Z*C.C)=C.Cᴴ*Z*(C.C*C.Cᴴ)*Z*C.C := by noncomm_ring
    _=1 := by rw [C.right,mul_one,mul_assoc C.Cᴴ Z Z,Z_sq,mul_one,C.left]

theorem U_V (C : Coin) : U C*emb (V C)*adj (U C)=emb Z := by
  rw [U,adj_mul,emb_adj,V]
  rw [←emb_mul,←emb_mul]
  calc
    shift*emb C.C*(emb C.Cᴴ*emb Z*emb C.C)*(emb C.Cᴴ*adj shift)=
      shift*(emb C.C*emb C.Cᴴ)*emb Z*(emb C.C*emb C.Cᴴ)*adj shift := by noncomm_ring
    _=emb Z := by simp only [emb_mul,C.right,emb_one,mul_one]; rw [shift_Z_commute,mul_assoc,shift_right,mul_one]

theorem adj_pow (f : Laurent) (n : ℕ) : adj (f^n)=(adj f)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,adj_mul,ih,pow_succ']

theorem left_power (C : Coin) (n : ℕ) : adj ((U C)^n)*(U C)^n=1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,adj_mul]; calc
      adj (U C)*adj (U C^n)*(U C^n*U C)=adj (U C)*(adj (U C^n)*U C^n)*U C := by noncomm_ring
      _=1 := by rw [ih,mul_one,left_U]

def K (C : Coin) (n : ℕ) : Laurent := adj ((U C)^n)*deriv ((U C)^n)

theorem K_zero (C : Coin) : K C 0=0 := by simp [K]

theorem K_succ (C : Coin) (n : ℕ) : K C (n+1)=emb (V C)+adj (U C)*K C n*U C := by
  unfold K
  rw [pow_succ,adj_mul,deriv_mul]
  calc
    adj (U C)*adj (U C^n)*(deriv (U C^n)*U C+U C^n*deriv (U C))=
      adj (U C)*(adj (U C^n)*U C^n)*deriv (U C)+adj (U C)*(adj (U C^n)*deriv (U C^n))*U C := by noncomm_ring
    _=_ := by rw [left_power,mul_one,U_deriv]

def A (C : Coin) (n : ℕ) : ℝ := (tr (emb Z*K C n)).re/2

def B (C : Coin) (n : ℕ) : ℝ := (tr (emb (V C)*K C n)).re/2

theorem recurrence (C : Coin) (n : ℕ) : B C (n+1)=1+A C n := by
  unfold B A
  rw [K_succ,mul_add,map_add,emb_mul,V_sq,tr_emb,Matrix.trace_one]
  have e : tr (emb (V C)*(adj (U C)*K C n*U C))=tr (emb Z*K C n) := by
    rw [←mul_assoc,←mul_assoc (emb (V C)), tr_cyclic (emb (V C)*adj (U C)*K C n) (U C)]
    calc
      tr (U C*(emb (V C)*adj (U C)*K C n))=tr ((U C*emb (V C)*adj (U C))*K C n) :=
        congrArg tr (by simp only [mul_assoc])
      _=_ := by rw [U_V C]
  rw [e]
  change ((2:ℂ)+tr (emb Z*K C n)).re/2=1+(tr (emb Z*K C n)).re/2
  rw [Complex.add_re]; norm_num
  ring

theorem trace_V (C : Coin) : Matrix.trace (V C)=0 := by
  rw [V,Matrix.trace_mul_comm (C.Cᴴ*Z) C.C,←Matrix.mul_assoc,C.right,one_mul,Z_trace]

theorem trace_K (C : Coin) (n : ℕ) : tr (K C n)=0 := by
  induction n with
  | zero => simp [K_zero]
  | succ n ih =>
    rw [K_succ,map_add,tr_emb,trace_V,zero_add,tr_cyclic (adj (U C)*K C n) (U C),←mul_assoc,right_U,one_mul,ih]

end KNS
