import CFC
import Wiener
open scoped ContinuousFunctionalCalculus
namespace Barnes
theorem not_related_to_star_map {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [IsometricContinuousFunctionalCalculus ℝ (Op H) IsSelfAdjoint]
    (w : Wiener) (π : w.A → Op X) (ρ : w.A → Op H)
    (hs : ∀ a, ρ (star a) = star (ρ a))
    (hdec : PowerDecay (π (generator w))) (hne : π (generator w) ≠ 0)
    (D : Submodule ℂ X) (V : D →ₗ[ℂ] H)
    (hc : IsClosed (graphSubmodule D V : Set (X × H)))
    (hd : Dense (D : Set X)) (hr : DenseRange V) (hi : Function.Injective V)
    (inv : ∀ a (x : D), π a (x:X) ∈ D)
    (rel : ∀ a (x : D), V ⟨π a (x:X),inv a x⟩ = ρ a (V x)) : False := by
  let G := DenseGraph.ofOperator D V hc hd hr hi
  have h := ofOperator_intertwines D V hc hd hr hi (T := π (generator w)) (S := ρ (generator w)) (inv (generator w)) (rel (generator w))
  have hsa : IsSelfAdjoint (ρ (generator w)) :=
    (hs (generator w)).symm.trans (congrArg ρ (gen_star w))
  exact hne (closed_intertwining_obstruction G hdec hsa h).1
end Barnes
