import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic

open Set Metric TopologicalSpace
namespace IllanesObstruction
noncomputable section

/-- Nonempty finite subsets of X⊆ℝ of cardinality at most n.
The finite set stores no multiplicities. -/
structure FiniteSubsets (n : ℕ) (X : Set ℝ) where
  carrier : Finset ℝ
  nonempty : carrier.Nonempty
  card_le : carrier.card ≤ n
  subset : (carrier : Set ℝ) ⊆ X

namespace FiniteSubsets
variable {n : ℕ} {X Y : Set ℝ}

@[ext] theorem ext {s t : FiniteSubsets n X} (h : s.carrier = t.carrier) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- Regard the finite set as a nonempty compact subset of ℝ. -/
def toCompact (s : FiniteSubsets n X) : NonemptyCompacts ℝ :=
  ⟨⟨(s.carrier : Set ℝ), s.carrier.finite_toSet.isCompact⟩, by simpa using s.nonempty⟩

theorem toCompact_injective : Function.Injective (toCompact (n := n) (X := X)) := by
  intro s t h
  apply ext
  apply Finset.coe_injective
  exact congrArg (fun u : NonemptyCompacts ℝ => (u : Set ℝ)) h

/-- The actual Hausdorff metric on finite subsets, inherited from
Mathlib's Hausdorff metric on nonempty compacts. -/
noncomputable instance : MetricSpace (FiniteSubsets n X) :=
  MetricSpace.induced toCompact toCompact_injective (inferInstance : MetricSpace (NonemptyCompacts ℝ))

theorem dist_eq (s t : FiniteSubsets n X) :
    dist s t = Metric.hausdorffDist (s.carrier : Set ℝ) (t.carrier : Set ℝ) := rfl

/-- Every nonempty finite subset of X of cardinality at most n is
represented, and the representation forgets multiplicities. -/
def ofSet (s : Set ℝ) (hs : s.Finite) (hne : s.Nonempty)
    (hc : hs.toFinset.card ≤ n) (hsub : s ⊆ X) : FiniteSubsets n X :=
  ⟨hs.toFinset, by simpa using hne, hc, by simpa using hsub⟩

theorem ofSet_carrier (s : Set ℝ) (hs : s.Finite) (hne : s.Nonempty)
    (hc : hs.toFinset.card ≤ n) (hsub : s ⊆ X) :
    ((ofSet (n:=n) s hs hne hc hsub).carrier : Set ℝ) = s := by simp [ofSet]

def inclusion (hXY : X ⊆ Y) (s : FiniteSubsets n X) : FiniteSubsets n Y :=
  ⟨s.carrier,s.nonempty,s.card_le,s.subset.trans hXY⟩

theorem include_isometry (hXY : X ⊆ Y) : Isometry (inclusion (n:=n) hXY) :=
  Isometry.of_dist_eq (fun s t => by rw [dist_eq,dist_eq]; rfl)

theorem include_injective (hXY : X ⊆ Y) :
    Function.Injective (inclusion (n:=n) hXY) := (include_isometry hXY).injective

theorem include_continuous (hXY : X ⊆ Y) :
    Continuous (inclusion (n:=n) hXY) := (include_isometry hXY).continuous

end FiniteSubsets

abbrev IntervalSubsets (n : ℕ) := FiniteSubsets n (Icc (0:ℝ) 1)
abbrev LineSubsets (n : ℕ) := FiniteSubsets n (univ : Set ℝ)

#print axioms FiniteSubsets.dist_eq
#print axioms FiniteSubsets.include_isometry
end
end IllanesObstruction

