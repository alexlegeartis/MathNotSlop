import ABT.AgeLaw
import ABT.Mass
import ABT.Limit

/-!
# A counterexample to the age-ordered GEM conjecture

Arratia, Barbour and Tavaré, *A Tale of Three Couplings* (2006), §1.1.
The marginal tests below range over entire sequences. Consecutive coordinates
are stored together, with index zero denoting the first pair.
-/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

def Coupled {X : Type} [MeasureSpace X] (n : ℕ) (A : X → Cycles) (G : X → Sticks) : Prop :=
  Measurable A ∧ Measurable G ∧ volume.map G = volume.map gem ∧
  ∀ f : Cycles → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    (∫ w, f (A w)) = (∑ σ : PermN n, f (pairs (age n σ))) / Fintype.card (PermN n)

theorem valid (n : ℕ) : Coupled n (scheme true n) gem :=
  ⟨meas_cycles ..,meas_gem,rfl,fun _ hf hb ↦ permutation_law n 0 hf hb⟩

/-- A common probability space and a common GEM sample suffice for a counterexample. -/
def Conjecture : Prop :=
  ∀ (X : Type) [MeasureSpace X] [IsProbabilityMeasure (volume : Measure X)]
    (A : ℕ → X → Cycles) (G : ℕ → X → Sticks), (∀ n, Coupled n (A n) (G n)) →
    qbar ≤ liminf (fun n : ℕ ↦ (∫ w, l1 n (A n w) (G n w)) / Real.log n) atTop

theorem counterexample :
    (∀ n, Coupled n (scheme true n) gem) ∧
    (∀ n, Integrable (fun w ↦ l1 n (scheme true n w) (gem w))) ∧
    limsup (ratio (scheme true)) atTop ≤ qbar - (1 / 10^19) / 32 ∧
    liminf (ratio (scheme true)) atTop < qbar := by
  have h := improvement_of_ABT51 natural_limit
  have eq : δ = (1 / 10^19 : ℝ) / 32 := by norm_num [δ,γ,η]
  rw [eq] at h
  exact ⟨valid,integrable_distance true,h⟩

theorem refutation : ¬ Conjecture := by
  intro h
  exact (not_le.mpr counterexample.2.2.2) (h Ω (scheme true) (fun _ ↦ gem) valid)

end ABT

#print axioms ABT.permutation_law
#print axioms ABT.gem_mass
#print axioms ABT.endpoints
#print axioms ABT.log_gain
#print axioms ABT.natural_limit
#print axioms ABT.counterexample
#print axioms ABT.refutation
