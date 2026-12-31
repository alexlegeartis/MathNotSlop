Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

# The Sharp Radius for Simplex Cylinders (1988)

Alexey Kravatskiy.

Research led by OpenAI Dot.

**Original question.** Bárány and Füredi covered the convex hull of points in the unit ball by cylinders over hulls of prescribed-size subsets. The nearest point in each cylinder's base must be an orthogonal projection.

> We conjecture that the smallest value of \(\zeta\) for which Lemma 2 holds is \(((d-k+1)/(dk))^{1/2}\).

[Bárány and Füredi, Remark after Lemma 2, p. 655 (1988)](https://www.renyi.hu/~barany/cikkek/29.pdf#page=6). Here \(k\) is the number of vertices, not the face dimension. [Bezdek and Lángi's Open Problem 5 (2019)](https://doi.org/10.1201/9780429274572) is the equivalent Euclidean simplex-skeleton question.

**Answer.** The exact radius holds for all allowed dimensions and face sizes. For a simplex in the unit ball, the squared distance to its \(k\)-skeleton, now indexing by face dimension, is at most \((d-k)(1-|x|^2)/(d(k+1))\). A regular unit simplex centered at the origin attains the uniform bound. The proof chooses a facet using a shifted point, then projects the original point on that facet before descending a dimension.

## Related Work

The 1988 paper proves the endpoint cases and gives the regular-simplex lower bound. [Tinarrage (2026), §4.5, Corollary 2](https://arxiv.org/html/2606.25854v1#S4.SS5) gives the exact answer for at most \(\lfloor(d+1)/2\rfloor\) vertices in the face. For even $d$, the same numerical bound also follows at the adjacent size $d/2+1$. The new induction gives the remaining range and the pointwise factor; it does not assert an equal-weight approximation or a non-Euclidean extension.

[Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d1234dd23fe09bca77f86cfd424bdf932a546b51/results/geometry/barany-furedi-sharp-simplex-cylinders/lean) · [Proof PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib) · [Citation](CITATION.bib)

## AI Usage

OpenAI Dot developed the deletion estimate and shifted-point induction and formalized the proof in Lean.

## AI Reviewers

Independent OpenAI reviewers checked both proofs and the sources. The reviewer of this revision rebuilt all fourteen Lean modules.

[Proof](proof.md)
