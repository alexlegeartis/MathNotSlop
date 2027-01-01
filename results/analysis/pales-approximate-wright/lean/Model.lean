import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Pales
open Set
/-- Páles's distance-dependent Wright inequality, with the original factors four. -/
def Wright (I : Set ℝ) (ε δ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0:ℝ) 1,
    f (t*x+(1-t)*y) + f ((1-t)*x+t*y) ≤
      f x+f y+4*δ+4*ε*t*(1-t)*|x-y|
/-- Mrowiec's constant defect convention, using twice the parameter. -/
def ConstantWright (I : Set ℝ) (δ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0:ℝ) 1,
    f (t*x+(1-t)*y) + f ((1-t)*x+t*y) ≤ f x+f y+2*δ
/-- Páles's ordinary approximate convexity convention. -/
def ApproxConv (I : Set ℝ) (ε δ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0:ℝ) 1,
    f (t*x+(1-t)*y) ≤ t*f x+(1-t)*f y+δ+ε*t*(1-t)*|x-y|
def BoundedOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x ∈ I, |f x| ≤ M
def LocallyBounded (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b → BoundedOn (Icc a b) f
def LipschitzBound (I : Set ℝ) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ L*|x-y|
/-- Dimension-one specialization of J. Mrowiec (2003), publisher's Summary. -/
def MrowiecInput : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ ∀ a b : ℝ, a < b → ∀ c : ℝ, 0 ≤ c →
    ∀ f : ℝ → ℝ, ConstantWright (Ioo a b) c f →
      ∃ w : ℝ → ℝ, ConstantWright (Ioo a b) 0 w ∧
        ∀ x ∈ Ioo a b, |f x-w x| ≤ θ*c
/-- Ng's decomposition of exact Wright-convex functions, on nonempty open bounded intervals. -/
def NgInput : Prop :=
  ∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ, ConstantWright (Ioo a b) 0 f →
    ∃ (A : ℝ →+ ℝ) (g : ℝ → ℝ), ConvexOn ℝ (Ioo a b) g ∧
      ∀ x ∈ Ioo a b, f x = A x+g x
/-- Páles (2003), Corollary 4, converse direction, including zero parameters. -/
def ApproxInput : Prop :=
  ∀ I : Set ℝ, IsOpen I → Convex ℝ I → I.Nonempty →
    ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → ∀ f : ℝ → ℝ, ApproxConv I ε δ f →
      ∃ (g h l : ℝ → ℝ), ConvexOn ℝ I g ∧
        (∀ x ∈ I, |h x| ≤ δ/2) ∧ LipschitzBound I ε l ∧
        ∀ x ∈ I, f x = g x+h x+l x
theorem Wright.residual {I ε δ f} (H : Wright I ε δ f) (A : ℝ →+ ℝ) :
    Wright I ε δ (fun x => f x-A x) := by
  intro x hx y hy t ht
  have E : A (t*x+(1-t)*y)+A ((1-t)*x+t*y) = A x+A y := by
    rw [← map_add,show (t*x+(1-t)*y)+((1-t)*x+t*y)=x+y by ring,map_add]
  dsimp only
  linarith [H x hx y hy t ht]
end Pales
