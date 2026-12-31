# Closed Determinant Enumeration of 321-Avoiding Comb Extensions (2016)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1710

[Original question (Defant 2016, §4, preprint p.17)](https://arxiv.org/pdf/1608.03951v1#page=17). Published in *Journal of Combinatorics* 9(2) (2018), 233–257. A uniform, explicit nonrecursive finite sum of binomial determinants evaluates 321-avoiding extensions of naturally labeled posets, in particular both combs for arbitrary positive $s,t$. This answers the general enumeration question. The separate exact two-row alpha growth rate $27/4$ answers only the $t=2$ case of the fixed-tooth-length growth question. There is no closed-product or polynomial-time claim.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78b7e24ef93697fadc2a8682b8f82d8d65c9e4bf/results/combinatorics-and-graph-theory/defant-yakoubov-comb-321-determinant-enumeration/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics-and-graph-theory/defant-yakoubov-comb-321-determinant-enumeration/note.pdf)

First published 26 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The 20 Lean modules verify the complete enumeration and both comb specializations given the classical Kreweras determinant identity (the precise statement `DY.Kreweras`; Krattenthaler, *Lattice path enumeration*, Theorem 10.7.1, Eq. (10.41), p.614). The full two-row growth theorem is proved without additional mathematical inputs beyond Mathlib. The proof uses the actual naturally labeled poset and linear-extension count rather than a relaxed combinatorial object. The theorem statements of interest are `DY.poset_determinant`, `DY.alpha_poset_formula`, `DY.beta_poset_formula`, and `DY.alpha_literal_growth`.

An independent AI reviewer replayed all 20 exact modules, read the mathematical proof, checked the classical input and the original source scope, and inspected the 26 printed axiom lists. Only ordinary Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) occur. The determinant theorem is an explicit theorem argument, not an added global axiom. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a Mathlib checkout built with this toolchain, let `NOTEDIR` be the absolute path of this note's Lean directory. The following replay keeps compiled files out of the source directory; it runs the modules in dependency order, ending with the top-level statement and axiom audit in `Main.lean`.

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in OrderData Pattern Matching Encoding Bounds Determinant Posets Combs \
         CombFormula BlockAux LimitAux TwoRow UpperAux RowUpper RowBlocks \
         FactorialRate Growth RowExact CombPosets Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
