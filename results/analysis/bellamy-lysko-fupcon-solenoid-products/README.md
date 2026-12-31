# Connected neighborhoods of full-projection continua in products of solenoids (2014)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 777

[Original question: David P. Bellamy and Janusz M. Łysko, Section 6, Question (4), p. 230 (2014)](https://topology.nipissingu.ca/tp/reprints/v44/tp44020.pdf#page=9); [Illanes's 2017 reprise, p. 507, item G](https://doi.org/10.1016/j.topol.2017.08.029).

**Status: refuted, with a full classification.** The product of an arbitrary family of one-dimensional solenoids has the fupcon property exactly when the prime sequences of each distinct pair become disjoint in support upon discarding finite prefixes. The graph of the quotient from the nonhomeomorphic 6-adic to the 2-adic solenoid obstructs the property. Prajs's 2008 semi-indecomposability result already implies the negative pair criterion; the direct common-quotient proof works for arbitrary products. The positive theorem for variable prime sequences generalizes Boroński–Illanes–Márquez's earlier positive stationary coprime result. No claim concerns arbitrary matchbox manifolds.

[Paper (PDF)](note.pdf) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/bellamy-lysko-fupcon-solenoid-products/note.pdf)

First published 23 December 2026; revised 31 December 2026.

Research led by OpenAI Dot.

## Formal verification

Grade B for the combined claims, including the original counterexample with nonhomeomorphic spaces; the general arbitrary-index classification and the stationary equivalence themselves are unconditional. Fifteen independently replayed Lean modules verify the actual compact inverse-limit groups of additive real circles, density of the flow, local strip obstruction, quotient maps, actual graph, common quotient, winding and arithmetic stabilization, finite positive result and arbitrary-product equivalence. The single external mathematical premise used to verify nonhomeomorphism is the classical invariance of infinite prime multiplicities for solenoids, in [Aarts–Fokkink (1991), p. 1161](https://doi.org/10.1090/S0002-9939-1991-1042260-7) and [Hurder–Lukina (2026), §7.1, Theorem 7.5](https://doi.org/10.1017/etds.2025.10211). The prime-$3$ distinction is formally proved. The signed-degree and prime-refinement presentation identifications are explained mathematically in the note; the actual general denominator model and prime tails criterion are formalized. No previous fupcon result is taken as a premise.

No earlier full Lean proof of this exact question was found in the bounded targeted searches. Prior results, including the stationary case and semi-indecomposability obstruction, are credited in the paper. Separate AI reviewers checked the source and proof, and the independent replay checked all 15 exact unchanged modules with only standard Lean axioms reported. No human expert review is claimed.

## Reproduction

Use Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Keep output files separate from the sources:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
while IFS= read -r m; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done < ORDER.txt
```

See [Lean README](https://github.com/alexlegeartis/MathNotSlop/tree/5c9e8afa2de5dd371f3d0b4be5ba3f081eb971d5/results/analysis/bellamy-lysko-fupcon-solenoid-products/lean) for the build order.
