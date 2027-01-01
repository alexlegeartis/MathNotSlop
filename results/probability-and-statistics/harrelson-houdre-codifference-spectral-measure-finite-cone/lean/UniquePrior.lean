import Moments
namespace Codiff
open MeasureTheory
/-- Fourier uniqueness for finite positive Borel measures on the actual
compact unit circle. Classical, e.g. Brevig, Two footnotes to F. & M. Riesz,
opening p.1, arXiv:2407.06843v2. Follows from density of trigonometric
polynomials and uniqueness of integration against continuous functions. -/
def FourierUnique : Prop :=
  ∀ μ ν : Measure Circle, IsFiniteMeasure μ → IsFiniteMeasure ν →
    (∀ n : ℤ, momentZ μ n=momentZ ν n) → μ=ν

theorem all_moments_pos {μ ν : Measure Circle}
    (h : ∀ n : ℕ, momentZ μ (n:ℤ)=momentZ ν (n:ℤ)) :
    ∀ n : ℤ, momentZ μ n=momentZ ν n := by
  intro n
  cases n with
  | ofNat k => exact h k
  | negSucc k =>
    change momentZ μ (-((k+1:ℕ):ℤ))=momentZ ν (-((k+1:ℕ):ℤ))
    rw [moment_neg,moment_neg,h]
end Codiff
