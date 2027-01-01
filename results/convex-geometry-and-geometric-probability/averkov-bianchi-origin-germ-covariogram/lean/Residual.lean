import Mathlib.Topology.Baire.Lemmas
open Filter Set

theorem residual_rigidity {X ι : Type*} [TopologicalSpace X] [Countable ι]
    (good : X → Prop) (E : ι → Set X) (closedE : ∀ i, IsClosed (E i))
    (cover : ∀ x, ¬ good x → ∃ i, x ∈ E i)
    (test : Set X) (denseTest : Dense test)
    (exclude : ∀ x ∈ test, ∀ i, x ∉ E i) :
    {x | good x} ∈ residual X := by
  have avoid : ∀ᶠ x in residual X, ∀ i, x ∉ E i := by
    refine eventually_countable_forall.mpr fun i => ?_
    exact residual_of_dense_open (closedE i).isOpen_compl
      (denseTest.mono fun x hx => exclude x hx i)
  refine Filter.mem_of_superset (show {x | ∀ i, x ∉ E i} ∈ residual X from avoid) ?_
  intro x hx
  change good x
  by_contra hn
  obtain ⟨i, hi⟩ := cover x hn
  exact hx i hi
