# Lean verification: the optimal linear order in Koldobsky's discrete slicing problem

[`KoldobskySplit.koldobsky_discrete_slicing_theta`](KoldobskyTheta.lean) checks both inequalities in [the note](../solution.md). In every dimension $d\ge2$, for each origin-symmetric convex body $K\subset\mathbb R^d$ whose integer points span, the upper bound produces a nonzero **integer** normal and a central section with at least the claimed fraction of the integer points. The constant multiplying $d\operatorname{vol}$K$^{1/d}$ is independent of $d$ and (K). The lower bound uses the standard crosspolytope and holds against **all real normals**. It proves the matching order, not a sharp leading constant.

## External inputs

[`PublishedInputs`](KoldobskyFinal.lean) and [`CrosspolytopeFacts`](KoldobskyTheta.lean) are explicit theorem parameters:

- [Regev, Theorem 3.1 and its proof](https://arxiv.org/abs/1608.04945): a nonzero normal and the moderate-volume estimate.
- [Minkowski's second theorem, as stated by Alexander–Henk–Zvavitch, §4](https://arxiv.org/abs/1511.02702): the ambient volume bound from spanning integer points.
- [Freyer–Henk, (2.4) and Lemma 3.2 at $m=1$](https://arxiv.org/abs/2303.15976): the upper estimate on the shortest lattice width.
- Symmetric John's theorem and [Banaszczyk, Theorem 2.2](https://doi.org/10.1007/BF01445125): in Euclidean John position, $B_2\subset K\subset\sqrt d B_2$. The resulting bound on the product of width and covering radius is $d^{3/2}$. The parameter states this standard consequence for any lower bound on the width.
- [Freyer–Lucas, Proposition 1.6](https://doi.org/10.1007/s00605-022-01713-1): the upper and lower lattice count–volume estimates in the standard lattice. A larger covering radius weakens the estimates. The lower estimate for the interior implies the version for the closed body used here.
- [Brunn's central-section inequality, see Freyer–Henk, Eq. (4.1)](https://arxiv.org/abs/2303.15976): maximum volume at the central parallel section.
- The [classical crosspolytope example](https://arxiv.org/abs/1511.02702) supplies its body, exact volume and lattice-point count, and the bound of $2d-1$ lattice points in each central hyperplane.

Lean constructs the shortest primitive normal, proves the half-width transfer by Hahn–Banach and rounding, changes to volume-preserving integer coordinates, identifies the exact section counts, and combines all three regimes. The final theorem has only the kernel axioms `propext`, `Classical.choice`, and `Quot.sound`. The external inputs above appear as arguments, not new axioms.

## Replay

From this directory, with Lean via elan, Python 3 and Git:

```sh
lake update
lake exe cache get $(awk '/^import Mathlib/ { print $2 }' *.lean | sort -u)
lake env python3 verify.py
```

Lean 4.33.1 and Mathlib are pinned. The verifier uses an empty temporary build directory and ends by checking the combined endpoint.
