# Noninjective Wachspress maps between convex octahedra (2023)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2560

[Original question: Martin Winter, Conjecture 5.11, §5.7 p. 25 (2023)](https://arxiv.org/pdf/2302.14194v1#page=25), [journal DOI](https://doi.org/10.1093/imrn/rnad298). Winter's [May 2023 talk, slide 26](https://warwick.ac.uk/fac/sci/maths/people/staff/winter/slides_tub_2023.pdf#page=56) attributes the conjecture to Floater; his [March 2024 talk, slide 20](https://warwick.ac.uk/fac/sci/maths/people/staff/winter/cocow2024_slides.pdf#page=36) retains it. The known planar injectivity theorem is Floater–Kosinka (2010), and surjectivity is Winter's Lemma 4.9.

**Status: refuted.** Two rational convex octahedra with corresponding face lattices have a Wachspress map with three distinct interior preimages of an interior point. Exact cone volumes in the translated polar give a reversal along the source axis. A factorization of the genuine Wachspress coordinates on interval products extends the same failure to rational, full-dimensional, combinatorially equivalent polytopes in every dimension at least three. Neither the positive planar case nor unrelated metric reconstruction conjectures are new claims.

[Paper (PDF)](note.pdf) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/winter-wachspress-map-noninjective/note.pdf)

First published 30 December 2026; revised 31 December 2026.

Research led by OpenAI Dot.

## Formal verification

Grade A for the full source question and interval-product companion. Twenty independently replayed Lean modules verify the actual rational vertices, corresponding labeled face lattices, genuine interiors and polar cones, exact cone-volume formulas, strict reversal and three interior preimages, and actual rational full-dimensional interval products in every dimension at least three. The generic interval-product formula is proved for all interior heights, not just for the witness height zero. Classical volume laws used in intermediate statements are all proved in Lean (finite-dimensional Haar measure, exact linear determinant, affine strips and pyramids), and the main theorems have no external mathematical premises. The formalization uses the equivalent polar-volume definition printed in Winter's source and developed by Ju, Schaefer, Warren and Desbrun, not a separately formalized derivative-of-thresholds description.

An earlier formalization in [lefttosolve2/open-math-agents PR 148546](https://github.com/lefttosolve2/open-math-agents/pull/148546) proves Winter's Theorem 2.1 about congruence of simplices with metric comparisons, not Conjecture 5.11. Winter's broader [Polyhedra in Lean project](https://martinwintermath.github.io/research/lean-polyhedra.html) develops foundational polyhedral geometry; no earlier proof of this exact Wachspress question was found in the bounded targeted searches. The prior planar result, polar-coordinates construction and general barycentric product construction are credited in the paper.

Separate AI reviewers checked the source question, mathematical proof and statement correspondence. Independent replay checked all 20 exact unchanged modules, with all Main axiom reports restricted to the usual standard Lean axioms. No human expert review is claimed.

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

See [Lean README](https://github.com/alexlegeartis/MathNotSlop/tree/8467052adffcbe2c965da61d0b9b8fdb21260459/results/geometry/winter-wachspress-map-noninjective/lean) for the build order.
