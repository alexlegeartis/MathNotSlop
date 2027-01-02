import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
noncomputable section
namespace QiPoly
def C (M U V W : ℝ) := M^2*W-3*M*U*V+2*U^3
def δ (M U V W z : ℝ) := 2*M*W+M^2*z^3-3*(U*V+M*z*V+M*U*z^2)+6*U^2*z
def A (M U z : ℝ) := M*z-U
def S (M U V : ℝ) := M*V-U^2
def E (M U V r : ℝ) := A M U r*((A M U r)^2-3*S M U V)
def D (M U V r c z : ℝ) := (c*r-c*z)*((A M U r)^2-3*S M U V) +
  A M U r*(2*A M U r*(c*r-c*z)-3*(c*V+M*(c*z^2)-2*U*(c*z)))
lemma ident (M U V W z : ℝ) : M*δ M U V W z-2*C M U V W=E M U V z := by
  unfold δ C E A S; ring
lemma mixed (M U V r c z : ℝ) : M*D M U V r c z =
    3*c*(E M U V r-(A M U r+A M U z)*(A M U r*A M U z-S M U V)) := by
  unfold D E A S; ring
variable {M U V W : ℝ → ℝ} {x c z : ℝ}
lemma dC (m : HasDerivAt M c x) (u : HasDerivAt U (c*z) x)
    (v : HasDerivAt V (c*z^2) x) (w : HasDerivAt W (c*z^3) x) :
    HasDerivAt (fun t => C (M t) (U t) (V t) (W t)) (c*δ (M x) (U x) (V x) (W x) z) x := by
  refine HasDerivAt.congr_deriv (HasDerivAt.add (HasDerivAt.sub ((m.pow 2).mul w) (((m.const_mul 3).mul u).mul v))
    ((u.pow 3).const_mul 2)) ?_
  unfold δ; simp only [Pi.mul_apply,Pi.pow_apply]; ring
lemma dE (m : HasDerivAt M c x) (u : HasDerivAt U (c*z) x)
    (v : HasDerivAt V (c*z^2) x) (r : ℝ) :
    HasDerivAt (fun t => E (M t) (U t) (V t) r) (D (M x) (U x) (V x) r c z) x := by
  have a : HasDerivAt (fun t => A (M t) (U t) r) (c*r-c*z) x := HasDerivAt.sub (m.mul_const r) u
  have s : HasDerivAt (fun t => S (M t) (U t) (V t))
      (c*V x+M x*(c*z^2)-2*U x*(c*z)) x := by
    refine HasDerivAt.congr_deriv (HasDerivAt.sub (m.mul v) (u.pow 2)) ?_
    ring
  refine HasDerivAt.congr_deriv (a.mul (HasDerivAt.sub (a.pow 2) (s.const_mul 3))) ?_
  norm_num [D] <;> ring
end QiPoly
