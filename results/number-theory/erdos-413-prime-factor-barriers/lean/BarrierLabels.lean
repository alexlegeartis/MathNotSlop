import BarrierLaplace
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
namespace OSP.Erdos413

theorem fiber_weight {P J : Type*} [DecidableEq J] (p : Finset P) (s : Finset J)
    (label : P → J) (z : J → ℝ) (h : ∀ i ∈ p, label i ∈ s) :
    (∏ i ∈ p, z (label i)) = ∏ j ∈ s, z j ^ (p.filter (fun i => label i = j)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to' h z]
  simp only [Finset.prod_const]

theorem weighted_event_by_labels {I P J : Type*} [DecidableEq J]
    (A : Finset I) (s : Finset J) (p : I → Finset P) (label : I → P → J)
    (z : J → ℝ) (k : J → ℕ)
    (hlabel : ∀ i, ∀ b ∈ p i, label i b ∈ s)
    (hz0 : ∀ j ∈ s, 0 < z j) (hz1 : ∀ j ∈ s, z j ≤ 1) :
    (A.filter (fun i => ∀ j ∈ s, ((p i).filter (fun b => label i b = j)).card ≤ k j)).card ≤
        (∑ i ∈ A, ∏ b ∈ p i, z (label i b)) / ∏ j ∈ s, z j ^ k j := by
  have hh := weighted_event_bound A s z k
    (fun i j => ((p i).filter (fun b => label i b = j)).card) hz0 hz1
  simpa only [← fiber_weight _ _ _ _ (hlabel _)] using hh

#print axioms weighted_event_by_labels
end OSP.Erdos413
