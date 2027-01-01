import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped ContDiff
open Set Filter Topology
namespace GammaRatio
noncomputable section

def ratio (h x : ℝ) : ℝ := Real.Gamma (x+h) / Real.Gamma x
def R (h a : ℝ) (x : ℝ) : ℝ := ratio h x ^ a
def G (h : ℝ) : ℝ → ℝ := R h (1/h)
def P (h : ℝ) : ℝ → ℝ := deriv (G h)
def psi (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x
def omega (h x : ℝ) : ℝ := (psi (x+h)-psi x)/h
def Q (h x : ℝ) : ℝ := 1/(omega h x) - G h x
def diagonal (x : ℝ) : ℝ := Real.exp (psi x)

/-- The standard sign-of-all-derivatives definition on the open positive half-line. -/
def CM (f : ℝ → ℝ) : Prop := ContDiffOn ℝ ∞ f (Ioi 0) ∧
  ∀ (n : ℕ) (x : ℝ), 0<x → 0≤(-1:ℝ)^n*iteratedDeriv n f x

def BF (f : ℝ → ℝ) : Prop := (∀ x>0,0≤f x) ∧ ContDiffOn ℝ ∞ f (Ioi 0) ∧ CM (deriv f)

/-- The equivalent Pick characterization of complete Bernstein functions,
Schilling–Song–Vondracek, Theorem 6.2. The extension is holomorphic on the slit plane. -/
def CBF (f : ℝ → ℝ) : Prop := (∀ x>0,0≤f x) ∧
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Complex.slitPlane ∧
    (∀ x : ℝ, 0<x → F x = (f x : ℂ)) ∧ ∀ z : ℂ, 0<z.im → 0≤(F z).im

lemma ratio_pos {h x : ℝ} (hh : 0<h) (hx : 0<x) : 0<ratio h x :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hx)
lemma R_pos {h x : ℝ} (hh : 0<h) (a : ℝ) (hx : 0<x) : 0<R h a x :=
  Real.rpow_pos_of_pos (ratio_pos hh hx) _
lemma G_pos {h x : ℝ} (hh : 0<h) (hx : 0<x) : 0<G h x := R_pos hh _ hx
lemma ratio_one {x : ℝ} (hx : 0<x) : ratio 1 x=x := by
  unfold ratio
  rw [Real.Gamma_add_one hx.ne',mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hx).ne']
lemma G_one {x : ℝ} (hx : 0<x) : G 1 x=x := by
  unfold G R
  rw [ratio_one hx,div_one,Real.rpow_one]

lemma power_reduce {h x : ℝ} (hh : 0<h) (a : ℝ) (hx : 0<x) : (G h x)^(h*a)=R h a x := by
  unfold G R
  rw [← Real.rpow_mul (ratio_pos hh hx).le,show 1/h*(h*a)=a by field_simp]

lemma gamma_diff {x : ℝ} (hx : 0<x) : DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma (fun n => by have : 0≤(n:ℝ) := Nat.cast_nonneg n; linarith)
lemma ratio_diff {h x : ℝ} (hh : 0<h) (hx : 0<x) : DifferentiableAt ℝ (ratio h) x := by
  unfold ratio
  exact (((gamma_diff (show 0<x+h by linarith)).comp x ((differentiableAt_id.add_const h)))).div
    (gamma_diff hx) (Real.Gamma_pos_of_pos hx).ne'
lemma R_diff {h x : ℝ} (hh : 0<h) (a : ℝ) (hx : 0<x) : DifferentiableAt ℝ (R h a) x := by
  unfold R
  exact (ratio_diff hh hx).rpow_const (Or.inl (ratio_pos hh hx).ne')

lemma cm_nonneg {f : ℝ → ℝ} (hf : CM f) {x : ℝ} (hx : 0<x) : 0≤f x := by
  simpa [iteratedDeriv_zero] using hf.2 0 x hx

end
end GammaRatio
