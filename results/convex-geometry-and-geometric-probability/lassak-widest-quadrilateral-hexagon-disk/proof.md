# The original questions

Let $D$ have diameter $1$, and let $\lambda_n(D)$ be the largest minimum width of a convex polygon with at most $n$ vertices contained in $D$. Lassak [@lassak pp. 23--24] conjectures the quadrilateral value approximately $0.7698$, attained by his displayed kite. The printed $8\sqrt3/9$ is twice the intended number and exceeds the disk's diameter; both the geometry and decimal identify $4\sqrt3/9$. Separately, he expects the optimal hexagon value to be $(1/2+c/2-c^2)\sqrt{2+2c}$ for $c=(\sqrt{145}-5)/20$.

::: theorem
**Theorem 1**. *Both intended values are exact. In particular, setting $a=\frac12\arccos c$, $$\lambda_4(D)=\frac{4\sqrt3}{9},\qquad
\lambda_6(D)=F=\frac{\cos a-\cos5a}{2}
=\sin2a\sin3a.$$ The cyclic maximizing hexagons, up to reflection, rotation and relabeling, have four consecutive angular half-gaps $a$ and two adjacent half-gaps $B,C\in[\pi-5a,a]$ with $B+C=\pi-4a$.*
:::

# Cyclic reductions

A nondegenerate polygon can be enlarged within $D$ to a cyclic $n$-gon: extend rays from an interior point through its vertices to the circle, then take the convex hull and add more circle points if necessary. The chosen point lies in this hull because the ray directions positively span the plane, so the enlarged polygon contains the original. Width is monotone under inclusion; degenerate polygons have zero width.

Write cyclic vertex angles $\theta_i$, and let $2x_i=\theta_{i+1}-\theta_i>0$, with $\sum x_i=\pi$. The minimum width occurs perpendicular to a side: between changes of supporting vertices the width is a positive sinusoid with negative second angular derivative, so its minimum is at an endpoint. For side $i$, the width is the largest of the heights $$\frac{\cos x_i+\cos(\theta_j-\theta_i-x_i-\pi)}2
\tag{1}$$ over other vertices $j$, with cyclic angles lifted forward from $\theta_i$.

# The quadrilateral

For each side $i$ choose a farthest vertex, denoting $i+2$ by $R$ and $i-1$ by $L$ mod $4$. If all choices agree, the height formula in terms of chords shows the minimum width is at most $\min_j\sin x_j\le\sin(\pi/4)$: the height for $R$ is $\sin x_{i+1}\sin(x_i+x_{i+1})$, and for $L$ the analogous expression with $i-1$.

Otherwise some circular transition $R$ to $L$ occurs on successive edges $DA,AB$. Their heights are the altitudes of the triangle $ABD$ from $B$ to $AD$ and from $D$ to $AB$. If the angles at $A,B,D$ are $X,Y,Z$, these heights are $\sin X\sin Z$ and $\sin X\sin Y$ (circumdiameter $1$). Their minimum is at most $\sin X\cos(X/2)=2q(1-q^2)$ for $q=\sin(X/2)$. This has maximum $4/(3\sqrt3)$. The constant-choice case gives a smaller upper bound.

The kite $$(1/2,0),\quad (-1/6,\sqrt2/3),\quad (-1/2,0),\quad(-1/6,-\sqrt2/3)$$ attains the upper bound: the two sides incident with $(1/2,0)$ have maximal height $4\sqrt3/9$, the other two $\sqrt6/3$. This proves the quadrilateral claim.

# The hexagon

Let $\alpha=\pi/6$. Since $10c^2+5c-3=0$ and $\sin5a/\sin a=4c^2+2c-1$, we have $\sin a=5\sin5a$. Also $\alpha<a<\pi/5$. This relation gives $F>\cos\alpha$: on $(\alpha,a)$ the derivative of $(\cos u-\cos5u)/2$ is positive, since $\sin5u/\sin u$ strictly decreases from $1$ to $1/5$. The equivalent expression for $F$ in the original paper follows from $\cos5a=(4c^2-2c-1)\cos a$.

It suffices to consider cyclic hexagons of width exceeding $\cos\alpha$. For every side $i$, let $j$ be its farthest vertex and $d_i=\theta_j-\theta_i-x_i-\pi$. Formula (1) gives $\cos x_i,\cos d_i>\sqrt3-1>\cos(\pi/4)$, so $x_i<\pi/4$, $|d_i|<\pi/4$. Thus $j=i+3$ or $i+4$: $j=i+2$ has angular advance from the side midpoint at most $x_i+2x_{i+1}<3\pi/4$, and $j=i+5$ is excluded by reversal.

Encode the two choices by a bit $p_i=0$ or $1$. Define $M_i$ to have entry $1$ at $i$ and entry $2$ at the next $2+p_i$ indices, zero elsewhere, all indices mod $6$. The six selected widths are $$g_i(x)=\frac{\cos x_i+\cos(M_i x-\pi)}2,\qquad \sum_i x_i=\pi.
\tag{2}$$ Each $g_i$ is concave on $0\le x_i\le\pi/2$, $|M_i x-\pi|\le\pi/2$. Reflected reversal complements the bits, and cyclic relabeling rotates them. There are nine representatives: $$000000,\ 000001,\ 000011,\ 000101,\ 000111,\ 
001001,\ 001011,\ 001101,\ 010101.$$ Indeed take at most three ones by reflection and complementation, then classify their cyclic spacings.

#### Seven patterns are impossible.

At the regular point $x^0=(\alpha,\ldots,\alpha)$, the tangent inequality for (2), with $z=x-x^0$, reads $$g_i(x)-\cos\alpha\le \sin\alpha\,(z_{j_i}+z_{j_i+1}),
\quad j_i=i+1\ (p_i=0),\quad j_i=i+4\ (p_i=1).$$ This follows by differentiation, using $\sum z_i=0$ in the second case. Every selected sum must be positive, but the sums for all three indices of one parity add to zero. The following seven patterns all select a complete parity: $$\begin{array}{c|l}
p&\{j_i\}\\\hline
000000&0,1,2,3,4,5\\
000001&1,2,3,4,5\\
000101&1,2,3,5\\
001001&0,1,2,3,4,5\\
001011&0,1,2,3,4\\
001101&0,1,2,3,5\\
010101&1,3,5
\end{array}$$

#### Two exact concavity certificates.

For $000111$ take the reference $x^*=(b,a,a,a,a,b)$ with $b=\pi/2-2a>0$. For rows $i=1,2,3,4$, the gap $x_i^*=a$ and $M_i x^*-\pi=\pm(\pi-5a)$, so $g_i(x^*)=F$. For $000011$ take $x^*=(\pi-5a,a,a,a,a,a)$ and rows $i=2,3,4,5$ with the same property. Both actual and reference points satisfy the necessary concavity bounds for these rows.

The scaled gradients $(10/\sin a)\nabla g_i(x^*)=(1-2p_i)M_i-5e_i$, using $\sin a=5\sin5a$, form respectively the matrices $$\begin{pmatrix}
0&-4&2&2&0&0\\
0&0&-4&2&2&0\\
-2&0&0&-6&-2&-2\\
-2&-2&0&0&-6&-2
\end{pmatrix},\quad
\begin{pmatrix}
0&0&-4&2&2&0\\
0&0&0&-4&2&2\\
-2&-2&0&0&-6&-2\\
-2&-2&-2&0&0&-6
\end{pmatrix}.$$ In both, the weights $(1,2,2,1)/6$ give the weighted row sum $(-1,-1,-1,-1,-1,-1)$. Weighted addition of the four tangent inequalities therefore bounds their weighted sum of $g_i(x)$ by $F$, since $\sum_i(x_i-x_i^*)=0$. At least one selected width is at most $F$, giving the upper bound.

#### Attainment and equality.

For the first reference point, the other two chosen heights are $\cos b=\sin2a>F$, giving width at least $F$ and hence equality. This is Lassak's displayed hexagon. At a cyclic maximizer one of the two surviving certificates applies. Positive weights and strict concavity force $x_i=a$ for each of the four active rows, which are consecutive. The other gaps $B,C$ sum to $\pi-4a$; at least one of the two remaining selected widths is $(\cos B+\cos C)/2$. Hence $$\sin2a\cos((B-C)/2)\ge F=\sin2a\sin3a,$$ equivalent to $B,C\in[\pi-5a,a]$. Conversely all such $B,C$ in the first pattern give four heights $F$ and two heights at least $F$. Thus all the stated cyclic hexagons maximize.

# Scope and priority {#scope-and-priority .unnumbered}

Both intended constants of the original paper are proved. Lassak credits an earlier reduction identifying these disk values with the worst-case inscribed-width ratios over centrally symmetric planar convex bodies, so the corresponding two ratios follow already from his reduction. We do not claim an octagon optimum or classify arbitrary noncyclic equality cases. The complete official Left to Solve export (83,580 rows on 24 December 2026) and targeted literature searches found no exact earlier proof.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot (Astra 6.2 Ultra) developed the angular arguments and exact concavity certificates, checked the original numerical misprint, and screened priority sources.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review independently checked the primary statements, cyclic geometry, quadrilateral bound, seven pattern exclusions, both gradient certificates, and cyclic equality case.
