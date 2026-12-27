::: slopquestion
Is the dimension-two hypothesis in the generic uniqueness theorem for best unrestricted polytope approximation unnecessary?
:::

::: theorem
**Theorem 1**. *For every $d\ge3$ and fixed $n\ge d+1$, there is a nonempty open set of full-dimensional convex bodies in $\mathbb R^d$, each with uncountably many best unrestricted Hausdorff approximants with at most $n$ vertices. The constructed optimizers have exactly $n$ vertices and nonempty interior.*
:::

# Planar rigidity

Let $D$ be the unit disk, $m\ge3$, $c_m=\cos(\pi/m)$, $r_m=(1-c_m)/(1+c_m)$. If a polygon $T$ with at most $m$ vertices lies between $(1-r)D$ and $(1+r)D$, with $r<1$, then $r\ge r_m$. Indeed the radial directions of its vertices surround zero, and one angular gap is at least $2\pi/m$. The support in that gap's middle direction is at most $(1+r)c_m$ and at least $1-r$.

At equality every gap is exactly $2\pi/m$, and each radius must be $1+r_m$. Otherwise tilt the midpoint direction of a gap adjacent to a smaller-radius vertex slightly toward that vertex: the other adjacent projection decreases from at most $1-r_m$, while the smaller and all nonadjacent projections remain strictly below $1-r_m$. Contradiction. Thus equality forces a centered regular $m$-gon of circumradius $1+r_m$, and this polygon attains the distance.

# A target with rigid active vertices

Write $\mathbb R^d=E\oplus F$ with $E=\operatorname{span}(e_1,e_2)$, $k=d-2$, $m=n-k$. Take $L=12d$, $v_i=Le_i$, $3\le i\le d$, and $K_0=\operatorname{conv}(D\cup\{v_i\})$, identifying $D\subset E$. Let $b(K)$ be the minimum distance to compact polytopes of at most $n$ vertices, initially allowing lower-dimensional ones. The minimum exists: any bounded minimizing sequence has bounded lists of $n$ points (repeat vertices if necessary), and passage to a subsequence preserves their convex hull and distance. The function $b$ is 1-Lipschitz by the triangle inequality.

For a centered regular optimal $m$-gon $T\subset E$, put $Q_0=\operatorname{conv}(T\cup\{v_i\})$. The support functions are maxima of the same high-apex terms $Lu_i$ and respective planar terms $h_T(u_E),\|u_E\|$. Therefore $$|h_{Q_0}(u)-h_{K_0}(u)|\le r_m\|u_E\|,\qquad \|u\|=1.$$ Using the support-function characterization of Hausdorff distance yields $b(K_0)\le r_m$.

Conversely suppose $P$ has at most $n$ vertices and distance $r\le r_m$. For each $i\ge3$ choose a vertex $p^{(i)}$ with $p_i^{(i)}\ge L-r$. It is within $r$ of some $z\in K_0$; thus $z_i\ge L-2r$. Since $\sum_{j\ge3}z_j\le L$, no vertex can witness two indices. Also the coefficient of $v_i$ in $z$ is at least $1-2r/L$, so $\|p_E^{(i)}\|\le r+2r/L<1-r$, using $r\le1/3$. The selected $k$ high vertices cannot attain the support bound $h_P(u)\ge1-r$ in any horizontal unit direction. Therefore the remaining at most $m$ projected vertices alone enclose $(1-r)D$ and lie in $(1+r)D$. Planar rigidity yields $b(K_0)=r_m$, and every optimal $P$ has exactly $m$ remaining vertices with projections forming a regular $m$-gon. Their actual $F$-coordinates are zero: each is within $r_m$ of a point $z\in K_0$, so equality in $$1+r_m=\|p_E\|\le\|z_E\|+\|p_E-z_E\|\le1+r_m$$ forces $\|z_E\|=1,\ z_F=0$ and $p_F=0$.

# Uniform stability and free vertices

If $K_j\to K_0$, choose any minimizing $P_j$. With $e_j=b(K_j)+d_H(K_j,K_0)\to r_m$, we have $d_H(P_j,K_0)\le e_j$. The same high-vertex witness argument applies with $e_j$ in place of $r$ for large $j$; their projections have norms at most $e_j(1+2/L)<1-e_j$. The remaining at most $m$ projections therefore alone support the disk within error $e_j$; there must be exactly $m$ eventually, since $r_{m-1}>r_m$ (for $m=3$, fewer than three cannot enclose a disk). The vertex lists are uniformly bounded. Every convergent subsequence limits to a minimizer for $K_0$, with its regular planar base as established above. Thus, for any $\epsilon>0$, all minimizing bases of all sufficiently close targets are within $\epsilon$, point by point after ordering, of some centered regular optimal $m$-gon in $E$. This uniform conclusion follows by the contradiction subsequence argument.

Take $\eta=1/[12(L+1)]$. For all nearby $K$, in the set $U=\{u:\|u\|=1,\|u_F\|\le\eta\}$, base support is at least $(1-r_m)\sqrt{1-\eta^2}-\epsilon$. Every high vertex contributes at most $e(1+2/L)+(L+e)\eta$, $e=b(K)+d_H(K,K_0)$, strictly smaller than the base bound when $e$ is close to $r_m\le1/3$ and $\epsilon$ is small. Points $w_i$ in small balls around the exact $v_i$ are also inactive on $U$ (their support contributions are at most $L\eta+\rho$ for radius $\rho$). Thus replacing all high vertices by any such $w_i$ preserves the support of a fixed optimal base on $U$.

Outside $U$, the regular-base exact-apex model satisfies support error at most $r_m-\gamma$, where $\gamma=r_m(1-\sqrt{1-\eta^2})>0$. Choose $0<\rho<\gamma/8$ and a neighborhood on which $d_H(K,K_0)<\gamma/8$ and every optimal base is within $\gamma/8$ of some regular optimal $T$. The replacement polytope $P'$ is within $\gamma/8$ of $Q_0=\operatorname{conv}(T\cup\{v_i\})$. Hence outside $U$ its error is at most $r_m-3\gamma/4<b(K)$; on $U$ it has precisely the old optimal support and error at most $b(K)$. It is therefore optimal for every choice in the open product of balls.

All these polytopes are full-dimensional with exactly $n$ vertices, after shrinking the neighborhood if necessary: three regular base vertices and the $k$ exact apexes are affinely independent, uniformly over rotations of $T$, and this persists. Each base vertex is exposed by its corresponding regular radial direction, with strict margin over other base and high vertices; each high vertex uniquely maximizes its own coordinate. Moving one high vertex therefore changes the polytope and preserves optimality. This gives uncountably many distinct optima for every target in a nonempty open neighborhood of $K_0$. Full-dimensional bodies form an open subset of the complete Hausdorff space of compact convex sets, and are a Baire space. Such an open neighborhood cannot be contained in a first-category exception as in the original theorem.

# Related work and scope {#related-work-and-scope .unnumbered}

Gruber and Kenderov [@gk] prove the generic planar theorem and explicitly distinguish the general-dimensional inscribed/circumscribed problem. Our open-set obstruction concerns unrestricted Hausdorff polytopes. It refutes the joint conjecture as stated; the symmetric-difference clause alone is not settled.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the distant-apex construction, planar rigidity, uniform stability and free-vertex argument, and drafted the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source conjecture, angular bound, exact optimizer structure, uniform support slack and open-set conclusion.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
