# Strong π-metrizability is not inherited by regular-closed subspaces

Alexey Kravatskiy

## Original question

Fucai Lin and Shou Lin, [*π-Metrizable spaces and strongly π-metrizable spaces*, arXiv:1302.4192v1](https://arxiv.org/abs/1302.4192v1), *Houston Journal of Mathematics* 39(1) (2013), 273–285, [Question 3.5, preprint p. 7](https://arxiv.org/pdf/1302.4192v1#page=7), ask whether strongly π-metrizability is preserved under taking closures of open subspaces. The original paper assumes regular $T_1$ spaces.

A local π-base at a point $x$ is a family $\mathcal P_x$ of nonempty open sets such that each neighborhood of $x$ contains a member. Its members need not contain $x$. It is strong if every neighborhood contains all but finitely many members. A strong π-base is the union of such local families over all points. Strong π-metrizability means possessing a σ-discrete strong π-base; a countable strong π-base is sufficient. As in Lin–Lin, Definition 3.1 and the local singleton case in Theorem 3.12, we allow the one-member local family at isolated points. The infinite family at a nonisolated point agrees with Arhangel'skii's strong π-base convention.

## Theorem

There is a countable zero-dimensional Tychonoff space $X$ possessing a countable strong π-base and an open subset $U$ such that $\overline{U}$ has no strong local π-base at one point. In particular, it is not strongly π-metrizable.

## Proof

Let $Y=D\cup\{p\}$ be the classical Arens–Fort space, with $D=\mathbb N\times\mathbb N$ consisting of isolated points. An open neighborhood of $p$ contains all but finitely many points of each of all but finitely many rows $\{i\}\times\mathbb N$.

No sequence from $D$ converges to $p$ in $Y$: if a single row contains infinitely many terms, omit that row from a neighborhood of $p$. Otherwise select a sequence term from each of infinitely many distinct rows. Removing those selected points leaves a neighborhood of $p$, since at most one point is removed per row, but excludes infinitely many sequence terms.

Adjoin a disjoint countably infinite set $S=\{s_n:n\geq1\}$ and put $X=Y\cup S$. All points of $D\cup S$ are isolated. A set $W$ containing $p$ is open exactly when $W\cap Y$ is open in $Y$ and $W$ contains all but finitely many $s_n$. The conditions are stable under finite intersections and supersets containing $p$, and hence define a topology. Every open neighborhood of $p$ is closed, having an isolated complement. Every isolated singleton is closed because some neighborhood of $p$ omits it. Thus $X$ is a countable zero-dimensional Tychonoff space.

At an isolated point $x$, choose the one-member local family $\{\{x\}\}$. At $p$, choose $\mathcal P_p=\{\{s_n\}:n\geq1\}$. Any neighborhood of $p$ contains all but finitely many of those singletons. The union of all local families is the countable family of isolated singletons, which is σ-discrete (a countable union of one-member discrete families). Hence $X$ is strongly π-metrizable.

Set $U=D$. It is open, and $\overline U^{\,X}=Y$. Indeed, each neighborhood of $p$ meets $D$, while each $s_n$ is isolated. The induced topology on $Y$ is the original Arens–Fort topology: extend any neighborhood of $p$ in $Y$ by all of $S$.

Suppose $\mathcal Q$ is a strong local π-base at $p$ in $Y$. Each member is nonempty open and meets $D$. If the family is finite, pick a point of $D$ from each member and remove these finitely many points. The resulting neighborhood of $p$ contains no member of $\mathcal Q$, a contradiction. If the family is infinite, choose pairwise distinct members $Q_n$ and points $d_n\in Q_n\cap D$. Each neighborhood of $p$ contains all but finitely many $Q_n$, hence all but finitely many $d_n$. This contradicts the first observation that no sequence from $D$ converges to $p$.

This answers the entire Question 3.5 negatively. The same countable example also refutes inheritance of countable strong π-bases. It does not assert ordinary second countability of the topology.

## References

- F. Lin and S. Lin, [*π-Metrizable spaces and strongly π-metrizable spaces*, arXiv:1302.4192v1](https://arxiv.org/abs/1302.4192v1), *Houston Journal of Mathematics* 39(1) (2013), 273–285. Definition 3.1 and Question 3.5. [Journal issue](https://www.math.uh.edu/~hjm/Vol39-1.html).
- L. A. Steen and J. A. Seebach Jr., *Counterexamples in Topology*, 2nd ed., Springer, 1978, Example 26, pp. 54–55, [doi:10.1007/978-1-4612-6290-9](https://doi.org/10.1007/978-1-4612-6290-9). The Arens–Fort example is classical.
- A. V. Arhangel'skii, [*Two types of remainders of topological groups*](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0801/arhaleks.pdf), *Commentationes Mathematicae Universitatis Carolinae* 49(1) (2008), 119–126, p. 120. Definition of a strong π-base at a subset.

## AI Usage

OpenAI Dot developed the construction, argument, exposition and literature search.

## AI Reviewers

Two separate AI reviews of the exact proof, including a blinded control review, found no material mathematical or scope issue. Both conducted scoped priority searches. This is not human peer review or a claim of exhaustive priority verification.
