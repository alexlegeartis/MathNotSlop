import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Filter MeasureTheory
namespace Matejicka
noncomputable section

/-- DLMF 5.2.2: real digamma on the positive half line. -/
def psi (x : ℝ) : ℝ := deriv (fun z : ℝ => Real.log (Real.Gamma z)) x

def trigamma : ℝ → ℝ := deriv psi
def psi2 : ℝ → ℝ := deriv trigamma

def L (a b : ℝ) : ℝ := (b-a)/(Real.log b-Real.log a)
def D (a b : ℝ) : ℝ :=
  (b-L a b)*psi b+(L a b-a)*psi a-(b-a)*psi (Real.sqrt (a*b))

def k (z : ℝ) : ℝ := z/(1-Real.exp (-z))
def G (y : ℝ) : ℝ := trigamma (1/y)/y
def E (y : ℝ) : ℝ := y*deriv G y/G y
def F (s : ℝ) : ℝ := psi (Real.exp s)
def H (s : ℝ) : ℝ := Real.exp s*trigamma (Real.exp s)
def J (x : ℝ) : ℝ := 5*trigamma x+3*x*psi2 x
def T (h : ℝ) : ℝ :=
  ((Real.exp h)^2-1-2*h)/(2*h*(Real.exp h)^2-(Real.exp h)^2+1)

/-- Explicit previously established background, not the desired lower-scale
inequality. Smoothness: DLMF 5.2.2/5.15.1. Integral: Alzer--Kwong (2023),
p.14 immediately before (3.1). Critical sign: their Lemma 2.1, pp.4--5.
Strict normalized dilation: their Section 3, p.14, (3.1) and following argument. -/
structure Known : Prop where
  smooth : ContDiffOn ℝ 2 psi (Ioi 0)
  trigamma_integral : ∀ x : ℝ, 0 < x →
    trigamma x = ∫ t in Ioi (0:ℝ), Real.exp (-x*t)*t/(1-Real.exp (-t))
  critical_sign : ∃ c : ℝ, 0 < c ∧ J c = 0 ∧
    (∀ x : ℝ, 0 < x → x < c → J x < 0) ∧ (∀ x : ℝ, c < x → 0 < J x)
  dilation : ∀ t : ℝ, 1 < t →
    StrictMonoOn (fun a : ℝ => D a (a*t)/a) (Ioi 0)

def LowerCutoff (c : ℝ) : Prop :=
  0 < c ∧ ∀ a b : ℝ, 0 < a → a < b → b ≤ c → D a b < 0

def UpperCutoff (c : ℝ) : Prop :=
  0 < c ∧ ∀ a b : ℝ, c ≤ a → a < b → 0 < D a b

def Root (c : ℝ) : Prop :=
  0 < c ∧ -c*psi2 c/trigamma c=5/3

end
end Matejicka
