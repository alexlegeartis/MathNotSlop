import Banach
import MatrixBracket
namespace KMP
universe u
/-- Classical Auerbach orthogonalization reduction as explicitly stated in
Kadets–Martín–Payá 2006, p.170; it applies to the actual Z of norming-pair zeros. -/
def AuerbachInput : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∃ L : Submodule ℝ (Mat (Module.finrank ℝ E)), SkewClosed L ∧ Nonempty (Z E ≃ₗ[ℝ] L)

/-- Rosenthal 1985 Thm 3.2(a), also stated verbatim in KMP 2006 p.170. -/
def RosenthalInput : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    let n := Module.finrank ℝ E
    (n-1)*(n-2)/2 < zdim E → zdim E = n*(n-1)/2

end KMP
