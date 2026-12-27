module

public import Lift
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! Normal-coordinate computation for a one-dimensional warped factor.
For a sphere point p and tangent X use (p+sX)/√(1+b s²), b=|X|²/R².
For the ambient weight B write u=⟨Bp,p⟩, W=⟨Bp,X⟩, A=⟨BX,X⟩.
The curve has zero covariant acceleration at s=0. -/
noncomputable section
open Filter Topology
namespace Katz

def warpSq (u b W A s : ℝ) :=
  (1 + b*s^2) / (1 + u + 2*W*s + (A+b)*s^2)

/-- Mixed curvature expression in the normal chart, using g = a². -/
def mixed (u b W A : ℝ) :=
  let g := warpSq u b W A;
  -(deriv (deriv g) 0) / (2 * g 0) + (deriv g 0 / (2 * g 0))^2

private lemma quad (a b c x : ℝ) :
    HasDerivAt (fun t ↦ a + b*t + c*t^2) (b + 2*c*x) x := by
  convert! ((hasDerivAt_const x a).add ((hasDerivAt_id' x).const_mul b)).add
    (((hasDerivAt_id' x).pow 2).const_mul c) using 1
  push_cast; ring

theorem mixed_formula (u b W A : ℝ) (hu : 0 ≤ u) :
    mixed u b W A = (A - b*u) / (1 + u) - 3*W^2 / (1 + u)^2 := by
  let n := fun x : ℝ ↦ 1 + b*x^2
  let d := fun x : ℝ ↦ 1 + u + 2*W*x + (A+b)*x^2
  have hn (x) : HasDerivAt n (2*b*x) x := by simpa [n] using quad 1 0 b x
  have hd (x) : HasDerivAt d (2*W + 2*(A+b)*x) x := quad _ _ _ x
  have hp : 0 < 1 + u := by linarith
  have hz : d 0 ≠ 0 := by simpa [d] using hp.ne'
  have h' : deriv (warpSq u b W A) =ᶠ[𝓝 0] fun x ↦
      (2*b*x * d x - n x * (2*W + 2*(A+b)*x)) / (d x)^2 := by
    filter_upwards [(hd 0).continuousAt.eventually_ne hz] with x hx
    exact ((hn x).fun_div (hd x) hx).deriv
  have h'' := ((((hasDerivAt_id' (0 : ℝ)).const_mul (2*b)).mul (hd 0)).sub
    ((hn 0).mul (((hasDerivAt_id' (0 : ℝ)).const_mul (2*(A+b))).const_add (2*W)))).fun_div
      ((hd 0).pow 2) (pow_ne_zero 2 hz)
  unfold mixed
  dsimp only
  rw [h'.deriv_eq, h'.eq_of_nhds]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply] at h''
  rw [h''.deriv]
  simp [d, n, warpSq]
  field_simp
  ring

end Katz
