# The questions

Write $C_n(X)$ for the nonempty closed subsets of $X$ with at most $n$ connected components, in the Hausdorff metric. Illanes posed the circle cone problem in 2007 (Illanes 2007, Problem 5, p. 280) and later asked:

> “Is $C_n(S^1)$ the cone over a continuum for some (for all) $n\geq3$?” *Illanes (Illanes 2013, Problem 11.1(b), p. 51).*

The adjacent questions ask for a model at $n=3$ and an embedding in $\mathbb R^{2n}$. Problem 10.1 asks for the analogous embedding of the interval hyperspace for $n\ge4$.



**Theorem 1**. *Let $\mathbb T=\mathbb R/\mathbb Z$. Let $B_n$ consist of pairs $(V,\alpha)$, where $V$ is a nonempty subset of $\mathbb T$ of cardinality at most $n$ and $\alpha$ is a probability measure with $\operatorname{supp}\alpha\subseteq V$. Use Hausdorff convergence for $V$ and weak convergence for $\alpha$. Then $B_n$ is a compact continuum, and $$C_n(\mathbb T)\ \cong\ \operatorname{Cone}(B_n)\ \hookrightarrow\ \mathbb R^{2n}.$$ The full circle corresponds to the vertex. Both $C_n(\mathbb T)$ and $C_n([0,1])$ embed in $\mathbb R^{2n}$, and neither embeds in a smaller Euclidean space.*



# Collapse each occupied arc to a point

Let $D_n$ consist of the same pairs $(V,\lambda)$ but allow any finite nonnegative measure supported on $V$. In particular $V$ is recorded even if $\lambda=0$.



**Lemma 2**. *$C_n(\mathbb T)$ is the one-point compactification of $D_n$, with $\mathbb T$ at infinity.*





*Proof.* Normalize arclength $m$ to one. For $A\ne\mathbb T$ put $g=m(\mathbb T\setminus A)>0$. Its $k$ components are closed arcs, possibly singletons, separated cyclically by $k$ positive gaps. Define an absolutely continuous nondecreasing lift $F_A:\mathbb R\to\mathbb R$ by $$F'_A=\mathbf1_{\mathbb T\setminus A}/g\quad\text{a.e.},\qquad
 \int_0^1(F_A(x)-x)\,dx=0 .$$ Integrating the derivative and adjusting the additive constant gives a unique lift, and $F_A(x+1)=F_A(x)+1$. Its circle map $f_A$ collapses exactly the occupied arcs; consecutive marks are separated by their original gap lengths divided by $g$. Set $$V=f_A(A),\qquad \lambda=(f_A)_*(\mathbf1_A\,m/g).$$ The mass at a mark is the occupied length divided by $g$. At Hausdorff distance $\delta$, each of $A$ and $A'$ lies in the $\delta$-neighborhood of the other. Enlarging at most $n$ arcs adds length at most $2n\delta$, so $m(A\triangle A')\le4n\delta$. Hence away from the full circle the normalized derivatives converge in $L^1$ and the lifts converge uniformly on $[0,1]$. It follows that the marks converge in Hausdorff distance, and integration of continuous test functions gives weak convergence of the measures.

Conversely, given $(V,\lambda)$, put $g=(1+\lambda(\mathbb T))^{-1}$. In positive cyclic order, place an occupied arc of length $g\lambda(\{v_i\})$ followed by a gap of length $g$ times the positive cyclic distance from $v_i$ to the next mark (use distance one for a single mark). These lengths sum to one. The resulting set, started at any origin, has quotient marks $v_i+d$ for a common $d$, because the gaps have the prescribed quotient lengths. Translate the set by $-d$: the normalization gives $F_{A+s}(x+s)=F_A(x)+s$. This produces exactly $(V,\lambda)$. For uniqueness, match the component of a specified mark in two putative preimages. Their cyclic length lists agree, so the sets differ by a rotation; that rotation shifts the specified mark by its own angle and must be the identity.

The finite-subset space is compact; measures of uniformly bounded mass on $\mathbb T$ form a weakly compact space. Support on $V$ is a closed condition, so $D_n$ is locally compact with compact mass sublevels. Finally, $d_H(A,\mathbb T)$ is half the largest gap, and the sum $g$ lies between that gap and $n$ times it. Thus $A\to\mathbb T$ exactly when $\lambda(\mathbb T)=(1-g)/g\to\infty$. The extended map is a continuous bijection between compact Hausdorff spaces. ◻



# Separate radius from mass distribution

The number of marks can drop. For example, the least individual mass need not survive a collision. Instead we evaluate a single continuous function at every mark: $$K(x,y)=\sum_{m=0}^{\infty}2^{-m}\cos(2\pi m(x-y)),\qquad
 P_\alpha(x)=\int K(x,y)\,d\alpha(y),\qquad b=\min_{v\in V}P_\alpha(v).$$ The kernel matrix on distinct $x_1,\ldots,x_k$ is strictly positive definite: its quadratic form at $c\in\mathbb R^k$ is $\sum_m2^{-m}|\sum_j c_j e^{2\pi imx_j}|^2$, and the first $k$ frequencies form an invertible Vandermonde matrix.



**Lemma 3**. *The map $$H:B_n\times[0,\infty)\longrightarrow D_n,\qquad
 ((V,\alpha),t)\longmapsto (V,(t+P_\alpha-b)\alpha)$$ is a homeomorphism.*





*Proof.* Weak convergence of $\alpha$ gives uniform convergence of $P_\alpha$, since $\{K(x,\cdot):x\in\mathbb T\}$ is compact in the uniform norm. Thus minima converge under Hausdorff convergence of $V$, and $H$ is continuous, including at a collision.

For a prescribed $(V,\lambda)$ write $V=\{x_1,\ldots,x_k\}$ and $\lambda_i=\lambda(\{x_i\})$. Minimize over the probability simplex $$\frac12 a^\top K a-\sum_{\lambda_i>0}\lambda_i\log a_i .$$ The value is $+\infty$ at $a_i=0$ if $\lambda_i>0$. Compactness, lower semicontinuity and strict convexity give a unique minimizer, finite because the barycenter is admissible. Put $P_i=(Ka)_i$. Transfers between positive coordinates give $P_i-\lambda_i/a_i=\eta$, independent of $i$ there. A one-sided transfer to a zero coordinate gives $P_i\ge\eta$ there, and necessarily $\lambda_i=0$. Hence $t=\min_iP_i-\eta\ge0$, and on every coordinate $\lambda_i=a_i(t+P_i-\min_jP_j)$. Conversely these equations from $H$ supply precisely the sufficient first-order conditions for a convex minimum, with $\eta=\min_iP_i-t$. The minimizer determines $a$, and any positive coordinate determines $\eta$ and $t$. This proves bijectivity even for $\lambda=0$.

$B_n$ is compact by the closed support condition. The output mass lies between $t$ and $t+2\|K\|_\infty$, so the map extends to a continuous bijection of one-point compactifications and hence a homeomorphism. ◻



Compactifying $B_n\times[0,\infty)$ adds the cone vertex. The base is path connected: cutting the circle away from $V$, slide the marks linearly to one point and transport their masses, then rotate the singleton to a fixed basepoint. Together the lemmas prove the cone assertion and specify a model in particular for $C_3(\mathbb T)$.

# Embed the base in a convex boundary

Let $\eta_V$ be the distribution of a uniformly random circle point projected to its nearest mark in $V$. Ties occur at finitely many points. Every mark has positive mass since it is uniquely nearest on a small interval. If $V_j\to V$, nearest marks converge wherever the limiting nearest mark is unique. Dominated convergence gives $\eta_{V_j}\to\eta_V$ weakly. Thus $$(V,\alpha)\longmapsto \mu=(\alpha+\eta_V)/2$$ is continuous and injective: the support of $\mu$ recovers *all* the marks and then $\alpha=2\mu-\eta_V$.

Identify the circle with $|z|=1$. The first $n$ complex trigonometric moments map these measures into the convex body $$K_n=\operatorname{conv}\{(z,z^2,\ldots,z^n):|z|=1\}\subset\mathbb C^n .$$ It has nonempty real interior by linear independence of the constant, sine and cosine functions. For $\mu$ supported on $V$, its moment vector lies on the boundary: the nonconstant nonnegative trigonometric polynomial $\prod_{v\in V}|z-v|^2$ has degree at most $n$, hence defines a supporting affine functional vanishing at that vector. A probability measure with the same moments must also be supported on $V$. Integrating $\prod_{w\in V\setminus\{v\}}|z-w|^2$ then recovers each mass at $v$. Thus the moment vectors embed the compact $B_n$ in $\partial K_n$. The radial segments from an interior point to this copy of $B_n$ embed its cone in $\mathbb R^{2n}$: distinct boundary points lie on distinct rays.

An embedded closed semicircle induces an embedding $C_n([0,1])\hookrightarrow C_n(\mathbb T)$. In each space $n$ disjoint nondegenerate intervals can have their $2n$ endpoints varied independently in small disjoint neighborhoods, producing an embedded $2n$-cell. By dimension this excludes a smaller Euclidean embedding. This proves Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.

# Related Work

Illanes identified $C_2(S^1)$ as the cone over a solid torus (Illanes 2004); the circle question for higher orders appears in (Illanes 2007, 2013). His 2013 survey also records the embedding of $C_3([0,1])$ in $\mathbb R^6$. The present construction treats every order by the same formulas. By Martínez-de-la-Vega’s characterization for finite graphs other than the circle (Martínez-de-la-Vega 2006), it follows that, for each $n\ge2$, the nondegenerate finite graphs $G$ for which $C_n(G)$ is a cone are precisely the arc, the simple $m$-ods and the circle. The recent work (Illanes and Martínez-de-la-Vega 2024) models a quotient of the two-component hyperspace and studies homogeneity, rather than the higher-fold cone model. We do not identify $B_n$ with a familiar manifold or assert any product decomposition.

#### AI Usage.

OpenAI Dot’s topology research agent developed the marked-length representation, the convex minimization for a common radial coordinate, and the Voronoi–moment embedding. The note was prepared using AI.

#### AI Reviewers.

A second OpenAI Dot agent independently checked the phase normalization, continuity at collisions and at the full circle, the zero-mass optimality conditions, and the supporting-polynomial embedding and its dimension bound. No human or proof-assistant verification is claimed.





Illanes, Alejandro. 2004. “A Model for the Hyperspace $C_2(S^1)$.” *Questions and Answers in General Topology* 22: 117–30.





———. 2007. “Hyperspaces of Continua.” In *Open Problems in Topology II*, edited by Elliott Pearl, 279–88. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50032-6>.





———. 2013. “Models of Hyperspaces.” *Topology Proceedings* 41: 39–64. <https://topology.nipissingu.ca/tp/reprints/v41/tp41004s.pdf>.





Illanes, Alejandro, and Verónica Martínez-de-la-Vega. 2024. “Models and Homogeneity Degree of Hyperspaces of a Simple Closed Curve.” *Rocky Mountain Journal of Mathematics* 54 (3): 765–85. <https://doi.org/10.1216/rmj.2024.54.765>.





Martínez-de-la-Vega, Verónica. 2006. “Dimension of $n$-Fold Hyperspaces of Graphs.” *Houston Journal of Mathematics* 32: 783–99. <https://math.uh.edu/~hjm/Vol32-3.html>.




