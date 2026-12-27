# The classical Ewald conjecture implies Nill’s conjecture in dimensions three and four

**Alexey Kravatskiy · 7 December 2026**

## Question?

[Nill's generalized Ewald conjecture (2009), dimensions three and four](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.70144): do the symmetric lattice points of every smooth lattice polytope of dimension three or four with the origin in its interior contain a lattice basis?

## Answer

Yes, if the classical Ewald conjecture holds for smooth reflexive polytopes in arbitrary dimensions. The proof first obtains integral generation by projecting a smooth reflexive polytope. In ranks three and four convexity converts integral generation into a basis. Integral generation follows in all dimensions under the same assumption.

**Dimension four.** The same implication now holds in rank four, by a new exact, computer-assisted convex-basis theorem. The complete argument is in [the unified proof](solution.md), with a [standalone Node verifier](verify-rank-four.js) and a [shorter index-five certificate](index-five-cutoff.md).

**Lean scope.** The coordinate proof checks basis extraction through rank three and symmetric lattice projection. A separate file checks the integer cost bound for the index-four branch in rank four. See [the explicit inputs and replay](lean/README.md).

- [Proof](solution.md)
- [PDF: dimensions three and four](note.pdf) · [LaTeX](note.tex) · [Combined source](note-combined.md)
- [Original 3D PDF](note-three.pdf) · [Original 3D LaTeX](note-three.tex) · [Bibliography](refs.bib)

## Rank-five companion

The [rank-five obstruction](rank-five/README.md) shows that the convex
basis-extraction step does not extend to arbitrary centrally symmetric
convex bodies in dimension five. The example first contains a basis at
dilation \(6/5\); this does not refute either the classical Ewald conjecture
or Nill's generalization.

## Exact certificate reproduction

From this directory with Node.js 18 or newer:
```sh
node verify-rank-four.js --list
node verify-rank-four.js > replay.jsonl
node verify-rank-four.js --audit replay.jsonl
```
The list consists of 348 finite certificate keys and two rational cutoff rows. Scoped modes `--suite half4|half3|odd3|odd5|cutoffs` and `--case odd d A F lo:hi` are also available. The audit checks the coverage and consistency of outputs, not their provenance; witness verification requires the mathematical replay itself.

For the alternative index-five certificate, run `node verify-index-five-cutoff.js` and confirm all 48 per-tree records followed by the complete count. The finite residual consists of 24 whole-profile rows:
```sh
for A in 6 7 8 9; do node verify-rank-four.js --case odd 5 "$A" all; done
```
The signed-box replay uses exact integer splits and BigInt rational costs, with no numerical search or floating tolerance.
