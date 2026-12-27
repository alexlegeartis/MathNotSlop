# Lean replay: inverse domination counterexample

Tested with the official Lean 4.8.0 release; no Mathlib or external mathematical assumptions are required.

From this directory, run:

```sh
lean InverseDom.lean
```

The theorem `InverseDom.ordinary_counterexample` establishes exact domination number 9 with a unique minimum dominating set, exact inverse domination number 12, and exact independence number 11 for the explicit 42-vertex graph. The theorem quantifies over arbitrary predicates on its vertex type. The theorem `card_eq_vertexCount` identifies the mask-based cardinality with the count over a verified bijective enumeration of the 42 vertices. The graph is proved simple, symmetric, isolate-free and connected.

The file contains no `sorry`. Its printed axiom reports for the main theorem and cardinality bridge are `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool` (finite certificates replayed with `native_decide`). No unproved mathematical premises are used. The infinite family in the accompanying note is proved on paper; the Lean artifact formalizes the 42-vertex instance. A separate attempt to replace all native finite evaluations by kernel-only `decide` timed out; we do not claim kernel-only reflection.
