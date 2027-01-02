import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators
namespace KNS

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Laurent := AddMonoidAlgebra Mat ℤ
abbrev single (i : ℤ) (A : Mat) : Laurent := AddMonoidAlgebra.single i A
abbrev coeff (f : Laurent) (i : ℤ) : Mat := f.coeff i

-- A finite Laurent polynomial with matrix coefficients; no convergence issues.
def lift (F : ℤ→Mat→+Laurent) : Laurent→+Laurent :=
  (Finsupp.liftAddHom F).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem lift_single (F : ℤ→Mat→+Laurent) (i : ℤ) (A : Mat) :
    lift F (single i A)=F i A := by
  change Finsupp.liftAddHom F (Finsupp.single i A)=_
  exact Finsupp.liftAddHom_apply_single F i A

def singAdd (i : ℤ) : Mat→+Laurent where
  toFun := single i
  map_zero' := AddMonoidAlgebra.single_zero _
  map_add' := AddMonoidAlgebra.single_add _

def adjAt (i : ℤ) : Mat→+Laurent :=
  (singAdd (-i)).comp (Matrix.conjTransposeAddEquiv (Fin 2) (Fin 2) ℂ).toAddMonoidHom

def adj : Laurent→+Laurent := lift adjAt

def derivAt (i : ℤ) : Mat→+Laurent where
  toFun := fun A=>single i ((-(i:ℂ)) • A)
  map_zero' := by simp
  map_add' := by intro A B; rw [smul_add]; exact AddMonoidAlgebra.single_add i _ _

def deriv : Laurent→+Laurent := lift derivAt

@[simp] theorem adj_single (i : ℤ) (A : Mat) : adj (single i A)=single (-i) Aᴴ :=
  lift_single adjAt i A
@[simp] theorem deriv_single (i : ℤ) (A : Mat) : deriv (single i A)=single i ((-(i:ℂ)) • A) :=
  lift_single derivAt i A

@[simp] theorem single_mul (i j : ℤ) (A B : Mat) : single i A*single j B=single (i+j) (A*B) :=
  AddMonoidAlgebra.single_mul_single i j A B
@[simp] theorem coeff_single_same (i : ℤ) (A : Mat) : coeff (single i A) i=A := by simp [coeff]
@[simp] theorem coeff_single_ne {i j : ℤ} (h : i≠j) (A : Mat) : coeff (single i A) j=0 := by simp [coeff,h]
@[simp] theorem single_one : single 0 (1:Mat)=(1:Laurent) := rfl

-- Additive induction on finite support, allowing arbitrary matrix monomials.
theorem laurent_induction {P : Laurent→Prop} (f : Laurent) (hz : P 0)
    (ha : ∀ a b,P a→P b→P (a+b)) (hs : ∀ i A,P (single i A)) : P f := by
  change P (AddMonoidAlgebra.ofCoeff f.coeff)
  induction f.coeff using Finsupp.induction_linear with
  | zero => exact hz
  | add a b ia ib => exact ha _ _ ia ib
  | single i A => exact hs i A

theorem adj_mul (a b : Laurent) : adj (a*b)=adj b*adj a := by
  induction a using laurent_induction with
  | hz => simp
  | ha a c ha hc => simp [add_mul,mul_add,ha,hc]
  | hs i A =>
    induction b using laurent_induction with
    | hz => simp
    | ha b c hb hc => simp [mul_add,add_mul,hb,hc]
    | hs j B => simp [Matrix.conjTranspose_mul,add_comm]

theorem deriv_mul (a b : Laurent) : deriv (a*b)=deriv a*b+a*deriv b := by
  induction a using laurent_induction with
  | hz => simp
  | ha a c ha hc => simp [add_mul,mul_add,ha,hc]; abel
  | hs i A =>
    induction b using laurent_induction with
    | hz => simp
    | ha b c hb hc => simp [mul_add,add_mul,hb,hc]; abel
    | hs j B =>
      simp only [single_mul,deriv_single,Matrix.smul_mul,Matrix.mul_smul,←AddMonoidAlgebra.single_add]
      rw [←add_smul]
      push_cast
      congr 2; ring

@[simp] theorem adj_one : adj (1:Laurent)=1 := by rw [←single_one,adj_single]; simp
@[simp] theorem deriv_one : deriv (1:Laurent)=0 := by rw [←single_one,deriv_single]; simp

theorem adj_adj (f : Laurent) : adj (adj f)=f := by
  induction f using laurent_induction with
  | hz => simp
  | ha a b ha hb => simp [ha,hb]
  | hs i A => simp

def ct : Laurent→+Mat where
  toFun := fun f=>coeff f 0
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ct_eq (f : Laurent) : ct f=coeff f 0 := rfl

def tr : Laurent→+ℂ := (Matrix.traceAddMonoidHom (Fin 2) ℂ).comp ct

theorem tr_eq (f : Laurent) : tr f=Matrix.trace (coeff f 0) := rfl

theorem tr_cyclic (a b : Laurent) : tr (a*b)=tr (b*a) := by
  induction a using laurent_induction with
  | hz => simp
  | ha a c ha hc => simp [add_mul,mul_add,ha,hc]
  | hs i A =>
    induction b using laurent_induction with
    | hz => simp
    | ha b c hb hc => simp [mul_add,add_mul,hb,hc]
    | hs j B =>
      rw [single_mul,single_mul,tr_eq,tr_eq,add_comm j i]
      by_cases h : i+j=0
      · rw [h,coeff_single_same,coeff_single_same,Matrix.trace_mul_comm]
      · rw [coeff_single_ne h,coeff_single_ne h]

end KNS
