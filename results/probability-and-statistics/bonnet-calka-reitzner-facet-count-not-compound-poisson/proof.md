::: slopquestion
Does the number of facets of the unweighted typical cell of a stationary Poisson hyperplane tessellation follow a compound Poisson distribution?
:::

Let $F$ be the facet count of the unweighted Palm-typical cell in $\mathbb R^d$, $d\ge2$. For well-spread directional distributions, Theorems 1.1--1.2 of [@bcr] give $p_n=\mathbb P(F=n)>0$ for all $n\ge d+1$ and $$\log p_n=-\frac{2}{d-1}n\log n+O(n).$$ The literal unshifted compound Poisson statement cannot hold because $F\ge d+1$ while a Poisson number of jumps is zero with positive probability. We exclude even the shifted interpretation.

# Tail rigidity

Suppose an integer-valued nonconstant variable with minimum support $s$ is $s_0+\sum_{j=1}^N J_j$, where $N$ is Poisson of intensity $\lambda>0$ and the iid jumps may initially be arbitrary real values. The events $N=0$ and $N=1$ force integer shift and jumps. A negative jump with positive probability contradicts boundedness below by taking arbitrarily many such jumps. Thinning out zeros gives strictly positive integer jumps and $s_0=s$. If its tail satisfies $\log p_n/(n\log n)\to-\alpha$, then for each jump $j$ of positive mass $q_j$, $p_{s+kj}\ge e^{-\lambda}(\lambda q_j)^k/k!$. Stirling's formula forces $j\le1/\alpha$. Thus the jump support has finite maximum $M$, and $p_n\le\mathbb P(N\ge\lceil(n-s)/M\rceil)$ gives the opposite inequality $\alpha\ge1/M$ by the Poisson tail bound. Hence $M=1/\alpha$. In our setting $s=d+1$ and $M=(d-1)/2$, impossible when $d$ is even. In dimension 3 the only possible jump is 1, so $F$ would be $4+\operatorname{Pois}(2)$ because $\mathbb EF=6$ (also proved below). For isotropic tessellation, Schneider's exact vertex variance formula [@sch Theorem 1.2] gives $\operatorname{Var}f_0(Z)=(13/3)\pi^2-32$. Cells are simple, so $F=2+f_0(Z)/2$ by Euler's formula. Its variance is $(13/12)\pi^2-8\ne2$, a contradiction.

# Counting intensities

Use the signed-offset convention: the intensity measure on hyperplanes $u\cdot x=t$ is the pushforward of $\rho(du)dt$. Lebesgue-continuous offsets imply that each vertex arises from exactly $d$ hyperplanes with independent normals, almost surely (dependent simultaneous equations form a null set). The Poisson factorial moment formula and the change of variables $t_i=u_i\cdot x$ give vertex intensity $$\lambda_v=\frac1{d!}\int|\det(u_1,\ldots,u_d)|\prod_i\rho(du_i).$$ Choose a generic direction $w$ not orthogonal to any edge. At each simple vertex the local cones of adjacent cells are linear images of orthants. Exactly one orthant has all oriented rays with negative $w$-inner products, so exactly one cell has that vertex as its unique maximizer. In each of the $d$ incident hyperplanes, exactly one facet has the same maximizer. Convexity turns local maximality into global. Thus $\lambda_c=\lambda_v$ and $\lambda_f=d\lambda_v$. Counting by maximizers rather than any other translation-covariant selected points does not change intensities or translation-invariant shape marks, by stationary mass transport. Each facet belongs to two cells, giving $\mathbb EF=2d$.

# All dimensional counterexamples

Start with independent rate-one coordinate Poisson grids, then overlay independently an isotropic process of signed-offset intensity $\epsilon\sigma(du)dt$, with $\sigma$ the uniform spherical probability. The resulting direction law is well spread because it has a positive uniform component. A grid typical cell has independent exponential side lengths of mean one by the one-dimensional Palm gap law in each direction; its intensity is one. The determinant formula gives $$1\le\lambda_\epsilon\le\sum_{k=0}^d\binom dk\epsilon^k/k!\le(1+\epsilon)^d,$$ since with $k$ new directions the $d-k$ axis normals must be distinct, their ordered count is $d!/k!$, and each determinant has modulus at most one. Given an old rectangle with side lengths $L_i$, the number of new planes cutting it is Poisson with mean $\epsilon\int\sum_i|u_i|L_i d\sigma\le\epsilon\sum_iL_i$. Tangencies have zero offset measure. Thus the intensity of surviving uncut rectangular cells is at least $\mathbb E\exp(-\epsilon\sum_iL_i)=(1+\epsilon)^{-d}$. Every such cell has $2d$ facets. Therefore for the new typical cell, $$\mathbb P(F=2d)\ge (1+\epsilon)^{-2d}.$$ If $F$ were shifted compound Poisson, its minimum support would be $d+1$, and its positive jumps would satisfy $\lambda\mathbb EJ=d-1$, hence $\lambda\le d-1$. It follows that $\mathbb P(F=d+1)\ge e^{-(d-1)}$. But $2d\ne d+1$ and the grid estimate gives $$\mathbb P(F=d+1)\le1-(1+\epsilon)^{-2d}\le2d\epsilon.$$ Choose $\epsilon=e^{-(d-1)}/(4d)$ for a contradiction in every $d\ge2$. This uses the unweighted cell law, not the volume-biased zero cell. It disproves the universal conjecture without claiming that every well-spread law in odd dimensions fails.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the compound-Poisson tail rigidity and quantitative perturbed-grid counterexample. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked source tail scope, jump reduction, exact variance, stationary selected-vertex intensity and uncut-cell count.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
