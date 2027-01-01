import Local
import Mathlib.Analysis.Calculus.FDeriv.Basic
open Filter Set Topology
namespace Honey
noncomputable section
abbrev ConstraintSpace := (Fin 18 → ℝ) × (Fin 19 → ℝ)
def dihedral (σ : Fin 6 ≃ Fin 6) : Prop :=
  ∃ a : Fin 6, (∀ j, σ j = a+j) ∨ ∀ j, σ j = a-j
abbrev PairTest := {p : Fin 19 × Fin 19 × (Fin 6 ≃ Fin 6) // p.1 ≠ p.2.1 ∧ dihedral p.2.2}
abbrev Probe := Fin 19 ⊕ PairTest
def selectedProbe (t : ℝ) (mark : Fin 19 → Fin 6)
    (pick : PairTest → Fin 6) (j : Probe) (w : Move) : ℝ :=
  match j with
  | .inl i => edgeLen t w i (mark i)
  | .inr p => edgeLen t w p.val.1 (pick p) - edgeLen t w p.val.2.1 (p.val.2.2 (pick p))
structure RankWitness (t : ℝ) where
  M : Move →L[ℝ] ConstraintSpace
  derivative : HasStrictFDerivAt (constraint t) M 0
  surjective : Function.Surjective M
  mark : Fin 19 → Fin 6
  pick : PairTest → Fin 6
  L : Probe → Move →L[ℝ] ℝ
  probesDerivative : ∀ j, HasStrictFDerivAt (selectedProbe t mark pick j) (L j) 0
  probesNonzero : ∀ j, ∃ v, M v=0 ∧ L j v≠0

-- Precisely the already established local rank and augmented rank tests,
-- transported to arbitrarily small positive base perturbations (He §3 + App. A).
-- Neither a constraint curve nor a tiling is an input.
def RankInput : Prop := ∀ η : ℝ, 0<η → ∃ t : ℝ, 0<t ∧ t<η ∧ Nonempty (RankWitness t)
end
end Honey
