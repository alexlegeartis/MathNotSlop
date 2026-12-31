# Lean formalization of Note 1090

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Geometry, Slices, Lebesgue, Variation, CovDerivative, Inward, Maximum, ApproxBodies, Sharp, Triangle, TriangleBody, Fold, FoldNormalized, Similarity, FoldingTheorem, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The main statements in `namespace PrescribedRectangle` are:

- `original_conjecture`: for actual unit-area compact convex planar bodies with nonempty interior, every prescribed positive area at most $1/2$ has a rectangle whose four vertices lie on the frontier, with positive area and Euclidean perpendicular sides.
- `prescribed_rectangle`: the full unnormalized theorem, for every $0<R\le |K|/2$ with no smoothness or symmetry premise.
- `no_larger_factor`: the actual standard triangle of area $1/2$ refutes each universal factor greater than $1/2$.
- `folding_four_ninths`: a genuine affine half-plane cap whose area is at least $2|K|/9$ and whose full orthogonal reflection lies in $K$.
- `folding_measure_four_ninths`: the corresponding lower bound $4/9$ for the supremum of twice foldable cap area divided by $|K|$.
- `full_note`: all of the above primary and companion conclusions, consolidated.

The two typed established mathematical inputs are `Maximum.lean`'s `PrescribedRectangle.BrunnMinkowski2` (weighted Brunn–Minkowski for planar compact convex bodies with nonempty interior, [Gardner 2002 Eq. (2), p. 355](https://doi.org/10.1090/S0273-0979-02-00941-2)) and `FoldingTheorem.lean`'s `PrescribedRectangle.PublishedCapLemma` ([Goenka–Moore–Sun–White 2026 Lemma 3.6, p. 289](https://msp.org/pjm/2026/341-2/pjm-v341-n2-p.pdf#page=93), [2023 preprint p. 13](https://arxiv.org/pdf/2309.12597v1#page=13)). The former is applied to the body and its positive-area translated overlap, the latter to the proved boundary rectangle of area $4/9$. The definitions, actual hypotheses and applications are verified; these two earlier results themselves are not reproved in this development. No other external theorem premises occur. The covariogram argument replaces rather than purports to formalize the original rotating-strip proof.

An earlier Lean proof of Brunn–Minkowski is already available in OpenAI Math, [BrunnMinkowski.lean, `brunnMinkowski_fin`](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/ProjectionBodies/BrunnMinkowski.lean#L271) (6 October 2026); see also the [exact predicate](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/ProjectionBodies/BrunnMinkowski.lean#L18) and the [Euclidean inner-product-space statement](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/ProjectionBodies/BrunnMinkowski.lean#L305). It includes the two-dimensional inequality needed here, not the prescribed-area or folding conclusions. This development does not import it, prove the type conversion from it, or claim first formalization of this ingredient.
