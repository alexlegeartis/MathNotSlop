import Base
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

/-- Weierstrass normal convergence theorem for holomorphic Banach-valued functions.
Here specialized to the complex Hilbert space H. -/
def NormalInput : Prop := ∀ (U : Set ℂ) (F : ℕ→ℂ→H) (b : ℕ→ℝ),
    IsOpen U → Summable b → (∀ n,DifferentiableOn ℂ (F n) U) →
    (∀ n z,z∈U → ‖F n z‖≤b n) →
    DifferentiableOn ℂ (fun z=>∑' n,F n z) U

/-- Cauchy's coefficient estimate for scalar holomorphic functions, and Taylor's
theorem on a disk, using an upper bound on a centered circle. -/
def TaylorInput : Prop := ∀ (f : ℂ→ℂ) (z : ℂ) (r R A : ℝ),
    0<r → r<R → DifferentiableOn ℂ f (Metric.ball z R) →
    (∀ w,dist w z=r → ‖f w‖≤A) →
    ∃ a : ℕ→ℂ, (∀ n,‖a n‖≤A*(r⁻¹)^n) ∧
      ∀ w,‖w‖<r → HasSum (fun n=>a n*w^n) (f (z+w))

/-- The Cauchy estimate at zero, specialized to a polynomial. -/
def CoeffInput : Prop := ∀ (P : ℂ[X]) (s A : ℝ),
    0<s → (∀ z : ℂ, ‖z‖=s → ‖P.eval z‖≤A) →
    ∀ k, ‖P.coeff k‖≤A/(s^k)

/-- The three-circle inequality at radii s, 2s, 4s: the middle bound
is bounded by the geometric mean of the inner and outer bounds.
Closed disks rather than boundary circles follow by maximum modulus. -/
def ThreeInput : Prop := ∀ (P : ℂ[X]) (z : ℂ) (s A B : ℝ),
    0<s → 0<A → 0<B →
    (∀ w∈Metric.closedBall z s,‖P.eval w‖≤A) →
    (∀ w∈Metric.closedBall z (4*s),‖P.eval w‖≤B) →
    ∀ w∈Metric.closedBall z (2*s),‖P.eval w‖^2≤A*B

end
end Bourhim
