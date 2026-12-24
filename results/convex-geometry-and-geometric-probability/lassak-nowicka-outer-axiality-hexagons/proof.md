# Question and result

For a centrally symmetric planar convex body $K$ define $\operatorname{axs}(K)=|K|/\min_m|\operatorname{conv}(K\cup r_mK)|$, where $r_m$ is reflection in a line $m$ and vertical bars denote area. Lassak and Nowicka [@lassak p. 305, after Claim 4.2] conjectured that their $3/4$ estimate for affine-regular hexagons cannot be improved.

::: theorem
**Theorem 1**. *For each even integer $N\ge4$ and each nondegenerate affine image $H$ of a regular $N$-gon, $$\operatorname{axs}(H)>\cos(\pi/N),\qquad
 \inf_H\operatorname{axs}(H)=\cos(\pi/N).$$ For $N=6$ this refutes the conjecture and replaces it by the sharp bound $\sqrt3/2$. The $N=4$ case is already known from the original paper.*
:::

# Uniform bound and strictness

Centered mirror lines suffice. Choose axes so that a line of fixed orientation is $y=t$. The union of polygon vertices and reflected vertices has fixed abscissas and ordinates affine in $t$. At each abscissa, the upper ordinate of its hull is a maximum of affine functions of $t$ (over convex combination coefficients with prescribed abscissa), and the lower ordinate is a minimum. Thus the area between them is convex in $t$. Central symmetry makes it even, so it is minimized at zero. Compactness of mirror orientations gives a minimizing centered mirror. We will also use this fixed-abscissa convexity for shears.

By singular value decomposition and common scaling, write $H=T G_\theta$ with $T=\operatorname{diag}(R,1)$, $R>0$, and $G_\theta$ the unit-circumradius regular polygon with vertex angles $\theta+2\pi j/N$. Reflection over a principal axis commutes with $T$. In normalized coordinates the hull of original and reflected vertices lies on the unit circle with at most $2N$ vertices. In cyclic order, padding repeated vertices if necessary, successive angular gaps lie in $[0,2\pi/N]$ and sum to $2\pi$. By sine concavity the hull area is at most $N\sin(\pi/N)$. Since the polygon area is $(N/2)\sin(2\pi/N)$, this proves the weak bound. Equality requires the regular $2N$-gon, equivalent to $\theta\equiv\pi/(2N)$ modulo $\pi/N$; relabeling and reflection allow $\theta=\pi/(2N)$.

Conjugate the reflection through angle $\phi$ by $T$. In normalized coordinates it is $$A_R(\phi)=\begin{pmatrix}\cos2\phi&R^{-1}\sin2\phi\\
 R\sin2\phi&-\cos2\phi\end{pmatrix}.$$ Let $v_j$ denote the original unit vertices and $u_j$ the intervening unit-circle mid-angle vertices at $\phi=0$. Index the reflected vertices as $w_j(\phi)=A_R(\phi)v_{-j-1}$. The strict alternating convex order persists for small $\phi$. With $J$ the counterclockwise quarter-turn, $v_j-v_{j+1}=-2\sin(\pi/N)Ju_j$. The shoelace formula gives the normalized hull area $$\frac12\sum_j\det(v_j-v_{j+1},w_j(\phi))
          =N\sin(\pi/N)\cos2\phi .$$ Indeed the cross coefficient is $\sin(\pi/N)(R-R^{-1})\sum_j(u_j)_x(u_j)_y=0$ by the equally spaced angles. A sufficiently small nonzero $\phi$ strictly decreases the area. Thus no finite affine image attains the lower bound.

# Sharpness through flattening

Set $G=G_{\pi/(2N)}$, $H_R=\operatorname{diag}(R,1)G$ and let $R\to\infty$. Let $F_R=\min_\phi|\operatorname{conv}(G\cup A_R(\phi)G)|$. We know $F_R\le N\sin(\pi/N)$. Choose minimizing angles with $\cos2\phi\ge0$, possible since $G$ is centrally symmetric and perpendicular mirrors give negated images. The normalized hull contains $\pm\cos(\pi/N)e_x$ from the inscribed disk. Each reflected vertex $(X,Y)$ therefore has bounded ordinate $Y$ by the triangle area with these two points. In particular for $v_0$ with positive $x$ coordinate the expression $R\sin2\phi(v_0)_x-\cos2\phi(v_0)_y$ is bounded. It follows that $R\sin2\phi$ is bounded.

Every sequence $R\to\infty$ has a subsequence on which $R\sin2\phi\to k$, $\cos2\phi\to1$ and $A_R(\phi)\to S_k$, where $S_k(x,y)=(x,kx-y)$. Areas of the finite-vertex hulls are continuous. It remains to show $F(k)=|\operatorname{conv}(G\cup S_kG)|\ge N\sin(\pi/N)$ for every $k$. By the fixed-abscissa argument $F$ is convex. At zero the vertices alternate as before, and for small $k$ the reflected vertices are $w_j=u_j+k(u_j)_x e_y$. The same shoelace formula now yields $$F(k)=N\sin(\pi/N)+k\sin(\pi/N)\sum_j(u_j)_x(u_j)_y
     =N\sin(\pi/N)$$ near zero. Convexity gives the global lower bound; every subsequential limit of $F_R$ must be this value. Hence $\operatorname{axs}(H_R)$ tends to $\cos(\pi/N)$, as required.

This concerns outer axiality of affine-regular even polygons only, not the inner intersection measure or the general centrally symmetric planar optimization.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the diagonal flattening and convex shear proof, and checked the exact question.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical and primary-source review checked the reflection, shoelace, convexity and compactness arguments. No absolute priority or formal verification is asserted.
