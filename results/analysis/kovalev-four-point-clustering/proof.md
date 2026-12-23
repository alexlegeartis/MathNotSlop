# A pair that must merge

For a metric space $X$, let $X(n)$ be its nonempty subsets of at most $n$ points, with the Hausdorff distance $d_H$. The Lipschitz clustering property (LCP) requires Lipschitz retractions $X(n)\to X(n-1)$ for all $n\ge2$. Kovalev asked:

> If a homeomorphic image of $\mathbb R^d$ has the LCP, is it a space of bounded turning? *Kovalev, [*Lipschitz clustering in metric spaces*](https://par.nsf.gov/servlets/purl/10338340#page=17), §7, Question 3, p. 17 (2022).*

We use the four-point comparison behind his Theorem 3.



**Theorem 1**. *Let $X$ be path-connected and let $R:X(4)\to X(3)$ be an $L$-Lipschitz retraction, $L\ge1$. Any two points $p,q\in X$ can be joined by a path of diameter at most $16(L+1)d(p,q)$.*





*Proof.* Assume $p\ne q$ and put $r=d(p,q)$, $D=(L+1)r$. For any further points $x,z$, let $A_z=\{p,q,x,z\}$. Since $R$ fixes $\{p,x,z\}$, deleting $q$ gives $$d_H(A_z,R(A_z))\le D.$$ If $X\subseteq\overline B(p,8D)$, any connecting path will do. Otherwise fix $x$ with $d(x,p)>8D$, follow a path from $x$ to $p$, and stop the first time its moving point $z$ reaches distance $3D$ from $x$.

Throughout this motion $R(A_z)$ lies in the union of two separated closed sets: $N=\overline B(p,D)\cup\overline B(q,D)$ and $M=\overline B(x,4D)$. Both contain a representative, and their distance exceeds $2D$. Thus $G_z=R(A_z)\cap N$ is a continuous family in $X(2)$: sufficiently close outputs match within their respective regions. At the start $G_x=\{p,q\}$. At the end $x,z$ have distance $3D$ and need two distinct representatives in $M$, so $G_z$ is a singleton.

Up to its first singleton time the pair $G_z$ has two continuous labels. Indeed disjoint small balls give local labels, so ordered distinct pairs form a two-sheeted covering of unordered distinct pairs. At the first collision both labels converge to the unique representative by Hausdorff continuity. Joining the two paths there connects $p$ and $q$ within $N\subseteq\overline B(p,2D)$. ◻



A homeomorphic image of $\mathbb R^d$ is path-connected, so this gives an affirmative answer to Question 3. The conclusion concerns diameter, not the length of a rectifiable path.

# The positive-measure case on the line

Kovalev’s Question 4 asks for a geometric description of real subsets with the clustering property and specifically suggests that positive-measure Cantor sets do not have it. The following classification covers *all compact sets of positive measure*. It leaves the general question for real subsets open.



**Theorem 2**. *For a compact $X\subseteq\mathbb R$ of positive Lebesgue measure, the following are equivalent:*

1.  *$X$ has the Lipschitz clustering property;*

2.  *$X(4)$ Lipschitz retracts onto $X(3)$;*

3.  *$X$ is a finite union of closed intervals, allowing singletons.*





*Proof.* The implication (3) to (1) is Kovalev’s Theorem 2 (Kovalev 2022), and (1) implies (2). For necessity, let $R$ be as in (2), and suppose there are infinitely many complementary gaps in the convex hull of $X$. Choose distinct gaps $(p_j,q_j)$ of lengths $r_j\to0$ whose endpoints converge to one $b$. Fix a Lebesgue density point $x\in X\setminus\{b\}$.

Write $D_j=(L+1)r_j$ and fix an integer $m>16L(L+1)$. Subdivide $[x,x+4D_j]$ into $m$ equal intervals of length $h_j=4D_j/m$. The complement of $X$ there has measure $o(D_j)<h_j$ for large $j$. Choose a point of $X$ in the interior of each interval. Starting at $x$, these points in increasing order give a chain with each step $<2h_j<r_j/(2L)$, ending at distance $>3D_j$ from $x$.

Apply $R$ to $\{p_j,q_j,x,z\}$ as $z$ follows this chain. As before the output is within Hausdorff distance $D_j$ of the input. Its near part lies in the closed $D_j$-neighborhood of $\{p_j,q_j\}$, and its remote part in $[x-5D_j,x+5D_j]$; these regions have distance greater than $2D_j$ for large $j$, since $x\ne b$. Consecutive near parts have Hausdorff distance $<r_j/2$. Initially the near part meets both $(-\infty,p_j]$ and $[q_j,\infty)$, so it continues to meet both: a representative cannot jump across a gap of length $r_j$. At the end two remote representatives are also required, since $d(x,z)>2D_j$. This contradicts the three-point limit. Thus there are finitely many complementary gaps, which gives (3). ◻



# Related Work and Scope

We adapt Kovalev’s Proposition 3 and Theorem 3 (Kovalev 2022). Density points replace the particular convergent sequence; the first-exit path controls diameter instead of length. The 2026 normed-space theorem (Kovalev 2026) addresses a different question. Null and nonclosed subsets of the line are not classified here.

# AI Usage

OpenAI Dot developed the first-exit and density-point proofs and checked the original questions.

# AI Reviewers

An independent OpenAI review checked the two proofs and their scope.





Kovalev, Leonid V. 2022. “Lipschitz Clustering in Metric Spaces.” *Journal of Geometric Analysis* 32: 188. <https://doi.org/10.1007/s12220-022-00928-w>.





———. 2026. “Lipschitz Clustering in Normed Spaces and Barycentric Spaces.” <https://arxiv.org/abs/2610.31555>.




