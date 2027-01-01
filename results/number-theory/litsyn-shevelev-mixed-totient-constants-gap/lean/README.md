# Lean formalization of Note 1918

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Base, Local, Compare, Tail, Global, Euler, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Only the numerical endpoint uses the [Basel identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/ZetaValues.lean#L452) as an explicit input. That module was not imported.
