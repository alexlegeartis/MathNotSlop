# Lean formalization of Note 2365

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Basics, Append, Mark, Count, Pairing, Invol, Steps, Restrict, Standard, Colors, Original, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The proof uses previously formalized general finite combinatorics in Mathlib, including [`Finset.orderIsoOfFin`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Sort.lean#L186) for ordered survivors, [`finSuccEquiv'`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Logic/Equiv/Fin/Basic.lean#L59) for deleting a selected finite index, [`Equiv.Perm.decomposeFin`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/GroupTheory/Perm/Fin.lean#L25) for cardinality of finite permutations, and [`Fintype.card_embedding_eq`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Fintype/CardEmbedding.lean#L40) for the injection count. The order-preserving insertion of an actual domino label and all problem-specific bijections and standardization arguments are checked locally. These general library ingredients do not constitute a prior formalization of this problem; no earlier exact marked-tiling Lean proof was identified in the targeted searches.
