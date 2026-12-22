# Nonconvex Grassmann-Angle Orbits (1968)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [References](refs.bib) · [Citation](CITATION.bib)

## Original questions

A Grassmann angle-sum vector can be read as the expected face vector of a random orthogonal projection. For all affine images of a fixed polytope, Grünbaum asked whether these expectations fill the relative interior of the convex hull of projection face vectors, and what happens to their affine span and convex hull at higher codimension.

> “It may be conjectured that (i) For \(m=1\) and each \(d\)-polytope \(K^d\),” \(\gamma^1(\mathcal K^d)=\operatorname{relint}\operatorname{conv}\{ f(K_i^{d-1}):i=1,\ldots,n\}\).
>
> Branko Grünbaum, [*Grassmann angles of convex polytopes* (1968), Remark 4(d)(i), p. 301](https://faculty.washington.edu/moishe/branko/BG64%20Grassmann%20angles.pdf#page=9).

## Result

The unconvexified equality is false. For the five-dimensional join of a regular hexagon and triangle, even the closure of the affine-orbit angle-sum range misses relative interior points. The convexified equality holds in every codimension, and the affine spans agree; these answer the two higher-codimension questions in the dimension convention established by Grünbaum's §3.

## Related Work

[Perles–Shephard (1967), Theorem (10)](https://doi.org/10.7146/math.scand.a-10860) proved the codimension-one convexified formula and used a one-line squeeze. The present note extends the squeeze to higher codimension and uses a separate Gaussian-limit argument for the counterexample. [Hinman (2025), §4](https://doi.org/10.37236/12797) uses Grassmann angles to bound face numbers, not to characterize the affine-orbit range.

## AI Usage

OpenAI Dot developed the hexagon–triangle join construction, the face counts and limiting Gaussian separation, and the extension of kernel squeezing to higher codimension. The proof is analytic.

## AI Reviewers

Independent OpenAI reviewers checked the original formulas and their dimensional convention, the projection counts, and the convexification and singular Gaussian limit arguments.
