::: slopquestion
Does qualitative stability of all approximately convex functions force finite affine dimension? Can the thickness assumption be removed from the qualitative-to-uniform stability theorems for approximately Jensen and affine functions?
:::

# Approximate convexity on arbitrary convex sets

For a convex set $D$ in a real vector space, call $f:D\to\mathbb R$ $\varepsilon$-convex if $$f(tx+(1-t)y)\le tf(x)+(1-t)f(y)+\varepsilon$$ for every $x,y\in D$ and $0\le t\le1$. Uniform approximability means finite uniform distance to a real-valued convex function.

::: theorem
**Theorem 1**. *Every approximately convex real-valued function on a nonempty convex set $D$ is uniformly approximable by a convex function if and only if $D$ has finite affine dimension.*
:::

The finite-dimensional direction is classical [@hu]. For completeness, if the affine dimension is $d$, form the convex envelope by the infimum of $\sum_i\lambda_i f(x_i)$ over finite convex combinations representing the argument. Each combination reduces to at most $d+1$ points without increasing that sum: move the weights along an affine dependence, oriented to make the objective nonincreasing, until one weight vanishes. Iteration terminates. Repeated application of $\varepsilon$-convexity with at most $d+1$ terms gives $f\le g+d\varepsilon$ for the convex envelope $g$, and $g\le f$; in particular this envelope is finite.

For the converse, choose $x_0\in D$ and an infinite affinely independent sequence $x_{j,i}\in D$, partitioned into blocks $j\ge1$, $1\le i\le n_j$ with $n_j\to\infty$. Extend the linearly independent differences $x_{j,i}-x_0$ to a Hamel basis of $V=\operatorname{span}(D-x_0)$. Let $P_j:V\to\mathbb R^{n_j}$ be the coordinate projection onto block $j$. For any $v\in V$ only finitely many $P_jv$ are nonzero.

On the simplex $\Delta_n=\operatorname{conv}(0,e_1,\ldots,e_n)$, write $H_n$ for the entropy in bits of the probability vector $(1-\sum_i y_i,y_1,\ldots,y_n)$. It is continuous, nonnegative, zero at vertices and equals $\log_2 n$ at $b_n=n^{-1}\sum_i e_i$. The entropy of a mixture is at most the mixture of the entropies plus the binary entropy of its mixing weights: regard the mixture as the marginal of a joint random selector and outcome. Hence $H_n$ is 1-convex.

For each $L>0$ define a finite function on the whole coordinate block by $$A_{n,L}(v)=\min_{y\in\Delta_n}\{H_n(y)+L\|v-y\|_2\}.$$ This is nonnegative, continuous (in fact $L$-Lipschitz), and zero at all vertices of $\Delta_n$. Given minimizers for two arguments, their convex combination is an admissible competitor for the combined argument. The entropy inequality and triangle inequality prove that $A_{n,L}$ is 1-convex on $\mathbb R^n$. As $L\to\infty$ we have $A_{n,L}(b_n)\to H_n(b_n)$: its value is bounded above by $H_n(b_n)$, so any minimizing $y_L$ satisfies $L\|y_L-b_n\|_2\le H_n(b_n)$ and continuity gives the lower limit. Choose $L_n$ with $A_{n,L_n}(b_n)\ge\log_2 n-1$, and write $A_n=A_{n,L_n}$.

Now put $$F(x)=\sup_j A_{n_j}(P_j(x-x_0)).$$ Every summand is 1-convex, and all but finitely many are zero at each $x$, so $F$ is finite, nonnegative and 1-convex. On each finite-dimensional affine section of $D$ even the union of the Hamel supports is contained in the union of the supports of a base point and finitely many basis vectors. Consequently only finitely many terms matter throughout such a section, and $F$ is continuous there.

For each chosen vertex $F(x_{j,i})=0$, whereas at $z_j=n_j^{-1}\sum_i x_{j,i}\in D$ we have $F(z_j)\ge\log_2 n_j-1$. If a convex $g$ were within a uniform constant $C$ of $F$, then $g(z_j)\le C$ by convexity, but $g(z_j)\ge F(z_j)-C$, an impossibility as $n_j\to\infty$. This proves the theorem.

The earlier example of Batko, Kominek and Tabor [@bkt Example 3] uses entropy on the positive Hamel cone, a particular convex set. The infimal-convolution extension above handles arbitrary prescribed convex sets, including signed coordinates, and the blockwise finite supremum preserves the large-deficit witnesses. This resolves the dimension question of [@ccp].

# Removing thickness from uniform stability

The second question admits a general linear formulation. Let $D$ be any set, $V=\mathbb R^{(D)}$ the space of finitely supported vectors with basis $e_x$, and $(r_j)_{j\in J}$ any family of equation rows with $M=\sup_j\|r_j\|_1<\infty$. Identify arbitrary real functions on $D$ with linear functionals on $V$. Put $\varepsilon(f)=\sup_j|f(r_j)|$ and let $S$ denote the exact solutions, annihilating all rows.

::: theorem
**Theorem 2**. *If every $f$ of finite defect has finite uniform distance to $S$, then there is a uniform finite constant $C$ such that some exact solution $s$ satisfies $\|f-s\|_\infty\le C\varepsilon(f)$ for every such $f$.*
:::

In fact the best scalar constant is $$C_* = \sup_{0\ne u\in R}\frac{\|u\|_A}{\|u\|_1},\qquad
 R=\operatorname{span}\{r_j:j\in J\},$$ where $\|u\|_A$ is the infimum of $\sum_j|c_j|$ over all finite representations $u=\sum_jc_jr_j$. If $R=\{0\}$ the assertion is immediate with constant zero. Otherwise $\|u\|_1\le M\|u\|_A$ gives a genuine norm on $R$.

The restriction $h=f|_R$ has atomic dual norm exactly $\varepsilon(f)$, since $\|r_j\|_A\le1$ and every atomic representation bounds $|h(u)|$. Every member of this dual extends algebraically to $V$.

Qualitative stability implies every such $h$ belongs to the inherited-norm dual $(R,\|\cdot\|_1)^*$ because a bounded correction $f-s$ restricts to $h$. Conversely, Hahn--Banach extends $h$ to a bounded functional $H$ on $V$ of equal norm. Then $s=f-H$ is exact and the least uniform distance equals $\|h\|_{1,*}$.

Both duals are Banach spaces even if $R$ is incomplete. The identity from the inherited-norm dual to the atomic-norm dual is bounded by $M$ and bijective. Open mapping gives $\|h\|_{1,*}\le C\|h\|_{A,*}=C\varepsilon(f)$. Hahn--Banach duality for the atomic norm identifies the best constant as $C_*$ and the preceding extension attains each optimal approximation.

Apply the theorem to Jensen rows $e_{(x+y)/2}-(e_x+e_y)/2$, and affine rows $e_{tx+(1-t)y}-te_x-(1-t)e_y$. Both families have $\ell_1$-norm at most two and impose exactly the respective equations. Thus the geometric thickness condition of [@ccp Theorems 3 and 4] is unnecessary. The atomic relation norm replaces the original thick-domain argument for open mapping. This is conditional, not unconditional Jensen or affine stability.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the block entropy extension and the atomic relation-space proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked both original questions, proofs and exact scalar duality.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
