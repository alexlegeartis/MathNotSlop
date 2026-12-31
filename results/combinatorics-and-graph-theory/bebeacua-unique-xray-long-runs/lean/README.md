# Lean formalization of Note 1216

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: XrayBasics, Family, LowExhaustion, Forcing, Conjecture, Padding, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

This is an independently checked alternative proof of the already published theorem family. The [Linked-Liszt repository note](https://github.com/Linked-Liszt/formal-math-exploration/blob/9f46973888ac95f9ff64819d6df45542e64d68be/results/permutation-xray-adjacent/PROOF.md), first committed 2 December 2026, has the same family, doubly stochastic uniqueness, largest-point padding and a [finite Lean certificate](https://github.com/Linked-Liszt/formal-math-exploration/blob/9f46973888ac95f9ff64819d6df45542e64d68be/results/permutation-xray-adjacent/Check.lean) for the order-nine counterexample. Pau Garcia-Milà, [Positive runs in permutation X-rays (13 December 2026)](https://github.com/Frontierz-AI/eureka-notes/blob/cd52235a70c9f3475717a56740dafb2ec684fa06/papers/permutation-x-rays/Permutation-X-rays.pdf), proved the sharp maximum and a stronger real doubly stochastic uniqueness statement; his [earlier Lean file](https://github.com/Frontierz-AI/eureka-notes/blob/cd52235a70c9f3475717a56740dafb2ec684fa06/missions/permutation-x-rays/lean/Xray.lean#L1525) formalizes the sharp bound and attainment. We inspected both earlier sources but did not replay them. Our package makes no priority claim and does not formalize the upper bound.
