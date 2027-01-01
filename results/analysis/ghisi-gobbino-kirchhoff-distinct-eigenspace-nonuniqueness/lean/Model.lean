import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Set Filter Topology Polynomial
namespace Kirchhoff
noncomputable section
abbrev Vec (n:ℕ) := Fin n → ℝ
abbrev Curve (n:ℕ) := ℝ → Vec n

def energy {n:ℕ} (lam x:Vec n) : ℝ := ∑ i,lam i*(x i)^2
def energyD {n:ℕ} (lam x y:Vec n) : ℝ := ∑ i,2*lam i*x i*y i
def dotA {n:ℕ} (lam x y:Vec n) : ℝ := ∑ i,lam i*x i*y i
def normA2 {n:ℕ} (lam x:Vec n) : ℝ := ∑ i,(lam i*x i)^2
def diag {n:ℕ} (lam x:Vec n) : Vec n := fun i=>lam i*x i
def eig {n:ℕ} (lam x:Vec n) (e:ℝ) : Prop := x≠0 ∧ diag lam x=e • x

/-- Established analytic linear scalar IVP theorem, specialized only to
polynomial coefficients (ordinary at zero with arbitrary convergence radius).
Figueroa-O'Farrill, Ordinary Differential Equations (2002), §7.2 Th 7.4 p.66.
Taking n=2, p(t)=0 and q(t) a polynomial gives this form. -/
def PolynomialIVP : Prop :=
  ∀ (q:Polynomial ℝ) (a b R:ℝ), 0<R →
    ∃ f g:ℝ→ℝ, f 0=a ∧ g 0=b ∧ ∀ t∈Ioo (-R) R,
      AnalyticAt ℝ f t ∧ HasDerivAt f (g t) t ∧ HasDerivAt g (-q.eval t*f t) t

/-- A classical coordinate solution of a time-dependent diagonal equation.
The component derivatives will be converted to vector derivatives as needed. -/
structure LinearPath {n:ℕ} (lam:Vec n) (c:ℝ→ℝ) (R:ℝ) (a b:Vec n) where
  f : Curve n
  g : Curve n
  f0 : f 0=a
  g0 : g 0=b
  analytic : ∀ t∈Ioo (-R) R,∀ i,AnalyticAt ℝ (fun s=>f s i) t
  diff : ∀ t∈Ioo (-R) R,∀ i,HasDerivAt (fun s=>f s i) (g t i) t
  accel : ∀ t∈Ioo (-R) R,∀ i,HasDerivAt (fun s=>g s i) (-lam i*c t*f t i) t

theorem departing_exists (H:PolynomialIVP) {n:ℕ} (lam a b:Vec n) (k:ℕ) :
    Nonempty (LinearPath lam (fun t=>1+t^k) 1 a b) := by
  classical
  have E (i:Fin n) := H (Polynomial.C (lam i)*(1+Polynomial.X^k)) (a i) (b i) 1 zero_lt_one
  choose f g hf hg h using E
  refine ⟨{
    f := fun t i => f i t
    g := fun t i => g i t
    f0 := funext hf
    g0 := funext hg
    analytic := fun t ht i => (h i t ht).1
    diff := fun t ht i => (h i t ht).2.1
    accel := ?_
  }⟩
  intro t ht i
  have A:HasDerivAt (g i) (-((Polynomial.C (lam i)*(1+Polynomial.X^k)).eval t)*f i t) t := (h i t ht).2.2
  simp only [Polynomial.eval_C_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X,neg_mul] at A
  simpa only [neg_mul] using A

def hval (w a b t:ℝ) : ℝ := a*Real.cos (w*t)+(b/w)*Real.sin (w*t)
def hvel (w a b t:ℝ) : ℝ := -a*w*Real.sin (w*t)+b*Real.cos (w*t)

lemma hval_diff {w:ℝ} (hw:w≠0) (a b t:ℝ) : HasDerivAt (hval w a b) (hvel w a b t) t := by
  have h := (hasDerivAt_id t).const_mul w
  have H := (((Real.hasDerivAt_cos (w*t)).comp t h).const_mul a).add
    (((Real.hasDerivAt_sin (w*t)).comp t h).const_mul (b/w))
  have E : a*(-Real.sin (w*t)*(w*1))+(b/w)*(Real.cos (w*t)*(w*1))=hvel w a b t := by
    unfold hvel
    field_simp [hw]
    <;> ring
  rw [E] at H
  exact H
lemma hvel_diff {w:ℝ} (hw:w≠0) (a b t:ℝ) :
    HasDerivAt (hvel w a b) (-(w^2)*hval w a b t) t := by
  have h := (hasDerivAt_id t).const_mul w
  have H := (((Real.hasDerivAt_sin (w*t)).comp t h).const_mul (-a*w)).add
    (((Real.hasDerivAt_cos (w*t)).comp t h).const_mul b)
  have E : (-a*w)*(Real.cos (w*t)*(w*1))+b*(-Real.sin (w*t)*(w*1))=-(w^2)*hval w a b t := by
    unfold hval
    field_simp [hw]
    <;> ring
  rw [E] at H
  exact H

def harmonic {n:ℕ} (w a b:Vec n) (hw:∀ i,w i≠0) :
    LinearPath (fun i=>(w i)^2) (fun _=>1) 1 a b where
  f:=fun t i=>hval (w i) (a i) (b i) t
  g:=fun t i=>hvel (w i) (a i) (b i) t
  f0:=by funext i; simp [hval]
  g0:=by funext i; simp [hvel]
  analytic:=by
    intro t ht i
    unfold hval
    fun_prop
  diff:=fun t _ i=>hval_diff (hw i) (a i) (b i) t
  accel:=fun t _ i=>by simpa using hvel_diff (hw i) (a i) (b i) t

end
end Kirchhoff
