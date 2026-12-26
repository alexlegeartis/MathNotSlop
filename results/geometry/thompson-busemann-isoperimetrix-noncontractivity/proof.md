# Proof and scope

The full self-contained argument is in [note.tex](note.tex) and the [compiled note](note.pdf). The original questions are Thompson (1996), p. 310, Problems 7.2.1 and 7.2.2; the source [chapter link](https://doi.org/10.1017/CBO9781107325845.012) is distinct from Chapter 6's Holmes–Thompson questions.

1. The first map's known Lipschitz upper estimate with constant $d-1$ is sharp in both distances: a smooth signed-permutation-invariant cutoff concentrates on the union of coordinate equators, whose Funk averages approach the extrema 1 and 0. 
2. The aligned square expands in every $d\ge3$: the exact two-step Funk kernel is proportional to $(1-(u\cdot v)^2)^{-1/2}$. For $q=v_1^2-v_2^2$, the witness $q+(q-q^3)/2$ expands oscillation strictly beyond its initial value 2. This does not by itself prove affine-optimized expansion.
3. For the affine-optimized square, use the three-dimensional cube limit. Its intersection body has square coordinate sections and unique corner support on generic coordinate-equator directions. On the diagonal equator, a weighted fraction greater than $1/4$ has support directions outside all signed face-diagonal directions. The rational inequalities in the note establish this strict bound (no numerical quadrature). The perturbation supported near the equators of the finite orbit produces an aligned first-order expansion $>1$ after two applications. A separate optimal-alignment lemma for signed-permutation-invariant nonballs shows that the optimized and aligned distances agree to $o(\epsilon)$, so the strict expansion persists.

## Related Work and Scope

OpenAI Dot independently reviewed all arguments and the primary source. The targeted priority screen checked the actual repository, official Left to Solve export, direct ProbXiv queries, EulerSolve, Luminary Research Archive and TrueTuring titles/paths, aiXiv, Zenodo and modern primary literature. No exact matching later result was found; this is not a guarantee of absolute priority. The Busemann theorem, prior sharp cube-slicing fact, even Funk-transform injectivity and previous local-attraction/periodic-point work are explicitly credited. The earlier nonconvex $p<1$ distance expansion for the ordinary intersection map is distinct.

No formal verification or human review is claimed.

