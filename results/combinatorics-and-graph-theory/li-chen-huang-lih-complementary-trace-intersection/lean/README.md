# Lean formalization of Note 1191

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Layers, RChoose, Fibres, ShadowInput, Ratio, Counts, Boundary, Weighted, Opt, OptPoint, Bound, Connect, Expansion, Middle, Chord, FibreChord, StarFamilies, WeightedTrace, Sizes, Equality, Large, Literal, Relabel, Actual, ActualBoundary, Statements, GroundTransport, Straight, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Pinned Mathlib [KruskalKatona.lean L301](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L301) theorem kruskal_katona_lovasz_form provides integer threshold shadow bound, with natural parameter and size lower bound. [L347](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L347) erdos_ko_rado provides EKR size via complement shadow disjointness. Neither supplies the real-parameter equality statement used here.
