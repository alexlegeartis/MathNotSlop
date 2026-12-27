::: slopquestion
Can a codimension-three subspace of a real cubic-norm space have no orthogonal two-dimensional subspace?
:::

Let $F=\ell_3^N(\mathbb R)$ and $E\subset F$ be linear. A subspace $K$ is orthogonal to $E$ in the source sense if every $x\in K$ satisfies $\operatorname{dist}(x,E)=\|x\|_3$. Put $W=E^\perp$ for the ordinary coordinate pairing. By convexity and differentiability of $\tfrac13\sum_i|x_i|^3$, this is equivalent to $G(K)\subset W$, where $G(x)_i=x_i|x_i|$.

::: theorem
**Theorem 1**. *The largest dimension of an orthogonal subspace is the largest number of nonzero vectors in $W$ with pairwise disjoint supports. For $0\le m\le N$, $$\min_{\operatorname{codim}E=m}\max_{K\perp E}\dim K
=\left\lfloor\frac{N}{N-m+1}\right\rfloor.$$*
:::

Suppose first $G(K)\subset W$ and $\dim K=k\ge2$. Identify $K$ with $\mathbb R^k$ by a linear injection. Its coordinate restrictions $\ell_i$ are linear forms; group nonzero ones by projective direction, writing $\ell_i=c_i\ell_J$ on group $J$. Then $$G(x)=\sum_J\ell_J(x)|\ell_J(x)|v_J,$$ where $v_J$ has coordinates $c_i|c_i|$ on its group and zero elsewhere. There are at least $k$ groups because the coordinate forms separate points. The scalar functions $\ell_J|\ell_J|$ are linearly independent. Indeed, for any group $J$ pick a point on $\ker\ell_J$ outside all other hyperplanes, possible since they are distinct and $k\ge2$. On a transverse affine line through this point all other terms are quadratic polynomials near zero (their signs are fixed). The $J$ term is a nonzero multiple of $t|t|$, with a nonzero jump in its second derivative at zero. In a vanishing linear combination its coefficient must be zero. Repeat for every group. Thus any functional annihilating the span of $G(K)$ also annihilates each $v_J$, so the spans agree. The $v_J$ are nonzero and disjointly supported in $W$. For $k=1$ take the gradient of a nonzero vector directly. Conversely suppose $w_1,\ldots,w_k\in W$ are nonzero with disjoint supports. Put $(x_h)_i=\operatorname{sgn}((w_h)_i)\sqrt{|(w_h)_i|}$. These vectors are independent and $G(\sum c_h x_h)=\sum c_h|c_h| w_h\in W$, proving sufficiency. Now $\dim W=m$. Every coordinate block of size $N-m+1$ intersects $W$ nontrivially by dimension. Partitioning into that many disjoint blocks gives the lower bound in the formula. For sharpness choose $N$ distinct real numbers $t_i$ and $$W=\{(p(t_1),\ldots,p(t_N)):\deg p\le m-1\}$$ for $m\ge1$. Each nonzero vector is supported on at least $N-m+1$ coordinates by the root bound. At most $\lfloor N/(N-m+1)\rfloor$ disjoint nonzero supports can occur. The case $m=0$ is immediate. This proves the theorem. For codimension three the expression is one exactly when $N\ge5$. At the least dimension $N=5$ take $t_i=i$ and $E$ the annihilator of the span of $(1)_i,(i)_i,(i^2)_i$. This gives a concrete cubic-norm example. The source had obtained the no-plane property in a quintic-norm construction; its cubic theorem was weaker [@bv21 Section 7]. The present result concerns real spaces and the exact cubic exponent, not even powers in general.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the signed-gradient jump argument and the sharp support-count criterion. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked both directions of the gradient characterization, hyperplane independence and Vandermonde extremizer.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
