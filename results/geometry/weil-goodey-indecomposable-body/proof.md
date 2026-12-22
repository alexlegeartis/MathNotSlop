# The question

A convex body $K$ is Minkowski-indecomposable if $K=L+M$ forces $L=t+\alpha K$ and $M=-t+(1-\alpha)K$ for some translation vector $t$ and $0\le\alpha\le1$. For $n\ge3$, let $I^n$ be the class of strictly convex Minkowski-indecomposable bodies in $\mathbb R^n$. Weil asked:

> The problem is to find/describe one element of $I^n$. *Weil, Problem 8, San Antonio AMS Special Session, p. 13 (2006) (Weil 2006)*

Goodey’s Problem 3 additionally calls for smoothness (Goodey 2009). Smooth means that each boundary point has a unique supporting plane, equivalently that the boundary is $C^1$. The category theorem already gives existence (Schneider 2014, Theorem 3.2.18 and following paragraph); see also (Lahr and Niemeyer 2025, footnote 23) for the distinction between existence and a concrete example. We give one determined body in each dimension as a recursive limit, not a closed-form surface.

# A finite summand estimate

Write $h_H$ for the support function of $H$ and $\omega_H=h_H(e_1)+h_H(-e_1)$. For a rational polytope $P$ put $R_P=\max(1,\max_v\|v\|_1)$, over its vertices $v$.



**Lemma 1**. *For every full-dimensional rational simplicial polytope $P$ there is a rational constant $C(P)$, computed below, with the following property. If a body $K=L+M$ satisfies $d_H(K,P)\le\delta$, then for $\alpha=\omega_L/\omega_K$ there is a vector $t$ such that $d_H(L,t+\alpha K)\le C(P)\delta$.*





*Proof.* Use the primitive outward integer normal $a_F$ of each facet, and at each vertex $v$ put $u_v=\sum_{F\ni v}a_F$. Choose supporting points $\ell_v,m_v$ of $L,M$ at $u_v$, so $k_v=\ell_v+m_v$ supports $K$ there. For facets incident to $v$ the nonnegative quantities $h_K(a_F)-a_F\cdot k_v$ sum to $\sum_{F\ni v}h_K(a_F)-h_K(u_v)$, which vanishes for $P$. Each is thus at most $B_v\delta$, where $B_v=\|u_v\|_1+\sum_{F\ni v}\|a_F\|_1$. The corresponding $L$-deficit is at most that of $K$, since the $L$- and $M$-deficits add. It follows also that $$|a_F\cdot(k_v-v)| \le (B_v+\|a_F\|_1)\delta .$$ For each vertex choose the first invertible matrix of $d$ incident facet rows in lexicographic order. The sum of absolute entries of its inverse, multiplied by the largest $B_v+\|a_F\|_1$ on the chosen rows, bounds $\|k_v-v\|/\delta$. Let $C_0$ be the maximum of these constants.

Use the linear map $T$ on the list $(\ell_v)_v$ with rows $a_F\cdot(\ell_v-\ell_w)$ for every edge $vw$ and containing facet $F$. Each row has magnitude at most $(B_v+B_w)\delta$. Its kernel consists precisely of lists $t+\lambda v$: the common facet normals at an edge span its perpendicular hyperplane, so an edge displacement must scale that edge. The edge scales agree on every triangular face by taking the sum of its three displacements. In a simplicial facet the edges are linked by triangles. The facet adjacency graph is connected, and adjacent facets share a ridge containing an edge because $d\ge3$, so there is a single scale.

Order vertices, facets, and edge endpoints lexicographically. Choose the first maximal nonsingular minor with rows $I$ and columns $J$. Solve $T_{I,J}c_J=(T\ell)_I$ and take all other coordinates of $c$ zero. The rows $I$ span the row space, so $\ell-c\in\ker T$. If $C_1$ is the sum of absolute entries of $T_{I,J}^{-1}$ times $\max_{vw}(B_v+B_w)$, then $\|\ell_v-t-\lambda v\|\le C_1\delta$ at every vertex.

For an arbitrary unit $u$ take a vertex $v$ supporting $P$. The $L$-deficit at $\ell_v$ is at most the $K$-deficit at $k_v$, even in this direction; the latter is $\le(1+C_0)\delta$. With $D=1+C_0+C_1$, $$|h_L(u)-t\cdot u-\lambda h_P(u)|\le D\delta.$$ At $u=\pm e_1$, this gives $|\lambda-\alpha|\omega_P\le2(D+1)\delta$, using $0\le\alpha\le1$ and $|\omega_K-\omega_P|\le2\delta$. Replacing $\lambda h_P$ by $\alpha h_K$ proves the stated estimate with $C(P)=(D+1)(1+2R_P/\omega_P)$. ◻



# Quantitative caps from polarity

Let $B$ be the unit ball, $D=C+sB$, where $s>0$, and $\beta B\subset D\subset RB$. In a unit direction $u$ of $D^\circ$ let $z=\rho_D(u)u=c+sn$, where $n$ is an outer unit normal and $c\in C$. A supporting point of $D^\circ$ is $x=n/(z\cdot n)$. For $y\in D^\circ$ set $E=1-z\cdot y$. Because $h_C(y)+s\|y\|\le1$, writing perpendicular components relative to $n$ gives $$E\ge s(\|y\|-n\cdot y),\qquad
  \|y_\perp\|^2\le 2E/(\beta s),\qquad
  (x-y)\cdot n=\frac{E+z_\perp\cdot y_\perp}{z\cdot n}.$$ Using $E\le1+R/\beta$ and $z\cdot n\ge\beta$ shows $$\|x-y\|^2\le
 \mathcal K(\beta,R,s)\big(h_{D^\circ}(u)-u\cdot y\big),
 \qquad
 \mathcal K(\beta,R,s)=R\left[
 \frac{2(1+2R^2/\beta^2)}{\beta s}
 +\frac{2(1+R/\beta)}{\beta^2}\right].
 \label{eq:cap}$$ Thus $x$ is unique. If a body $A$ has a cap bound of this form with constant $K_A$, $A+sB$ has one with $2(K_A+2s)$: split its support deficit for $a+sv$, $\|v\|\le1$, into the deficits of $a$ and $sv$, and use $\|sv-su\|^2\le2s^2(1-u\cdot v)$.

A body within Hausdorff distance $\eta$ of a body with cap constant $K_*$ has every exposed face of diameter at most $$2\eta+2\sqrt{2K_*\eta}.
  \label{eq:diam}$$ Indeed, approximate two points of the same exposed face by points of the reference body, each of support deficit at most $2\eta$, and compare both with its supporting point. For a reference $S\supset\beta B$, if $d_H(H,S)\le\eta\le\beta/2$, the inclusions $(1-\eta/\beta)S\subset H\subset(1+\eta/\beta)S$ also give $d_H(H^\circ,S^\circ)\le2\eta/\beta^2$.

# The body in each dimension

Fix $d\ge3$, and start with $P_0=\operatorname{conv}(e_1,\ldots,e_d,-\mathbf 1)$. For a rational polytope $P$ containing the origin in its interior, take $b_P=\min_F b_F/(2\|a_F\|_1)$, where the facet satisfies $a_F\cdot x\le b_F$. Then $b_PB\subset P$. Let $a_0$ be the largest dyadic $2^{-m}$, $m\ge1$, at most $b_{P_0}/4$.

At stage $j\ge1$ let $P=P_{j-1}$, $s=a_{j-1}/[16(R_P^2+1)]$, and $$A=(P^\circ+sB)^\circ,\qquad S=A+sB.$$ The radius of $A$ in direction $u$ is $1/(h_{P^\circ}(u)+s)$. Its difference from the radius of $P$ is at most $sR_P^2$, so $d_H(P,S)\le a_{j-1}/16$. Put $\beta=1/(R_{P^\circ}+s)$; then $\beta B\subset A\subset R_PB$. Use the explicit constants $$K_A=\mathcal K(1/R_P,R_{P^\circ}+s,s),\quad
 K_S=2(K_A+2s),\quad K_{S^\circ}=\mathcal K(\beta,R_P+s,s).$$ These are cap constants for the indicated bodies by (1), and $S\supset\beta B$.

Set $q=2^{-j}$, $T_*=\min(1,\beta^2/2)$, $C_*=\max(1,K_S,K_{S^\circ})$, and choose the approximation scale $$\delta_*=\min\{a_{j-1}/4,\ \beta/4,\
                 T_*q/16,\ T_*q^2/(256 C_*)\}.$$ Any body within $2\delta_*$ of $S$ has all primal and polar exposed face diameters at most $q$: both relevant approximation errors are at most $2\delta_*/T_*$, so apply (2).

Here is a rational simplicial approximation $P_j$ to $S$ with error below $\delta_*$. Put $$M=2d(R_P+R_{P^\circ}R_P^2+s)+d+1,$$ and take the smallest integer $m\ge1$ with $d\,2^{-m}<1$ and $M2^{-m}<\delta_*$. For $v,v'$ in the lexicographically ordered list of nonzero grid vectors in $[-1,1]^d\cap2^{-m}\mathbb Z^d$, use all ordered pairs to form the points $$\frac{v}{h_{P^\circ}(v)+s\|v\|}
  +\frac{sv'}{\|v'\|}.$$ Round each coordinate down to the $2^{-m}$ grid. If the rounded list has length $N$, add $\gamma(t_i,t_i^2,\ldots,t_i^d)$ to its $i$-th point, where $t_i=i/(N+1)$. Choose the largest dyadic $\gamma=2^{-\ell}\le2^{-m}/d$, $\ell\ge1$, also at most $$\min_p \frac{|c_r|}{2(1+\sum_{k>r}|c_k|)}.$$ Here $p(\gamma)=\sum_k c_k\gamma^k$ runs through the affine determinant polynomials of all $d+1$-tuples, and $r$ is the index of the first nonzero coefficient for each $p$. The leading coefficient is a nonzero Vandermonde determinant in the distinct $t_i$’s; the displayed bound keeps the first nonzero term dominant. Thus the convex hull $P_j$ is simplicial.

The normalized grid vectors form a $2d\,2^{-m}$-net of the unit sphere. The radial boundary map of $A$ has Lipschitz constant at most $R_P+R_{P^\circ}R_P^2$, from its displayed reciprocal support formula and $h_{P^\circ}\ge1/R_P$. The two sampled convex hulls approximate $A$ and $sB$; their Minkowski sum is the convex hull of all point sums. Rounding and shifting cost at most $(d+1)2^{-m}$ in distance. This proves $d_H(P_j,S)\le M2^{-m}<\delta_*$, and in particular $P_j$ contains the origin in its interior.

Finally take $a_j$ to be the largest dyadic $2^{-m}$, $m\ge1$, at most $\min\{a_{j-1}/4,\delta_*,2^{-j}/C(P_j)\}$. All stage specifications are finite: polar vertices and facets are determined by rational linear equations and inequalities; rounding requires only comparison of algebraic numbers with rationals.

The stage displacement is $d_H(P_j,P_{j-1})<a_{j-1}/2$. Consequently $K=\lim_jP_j$ exists and $d_H(K,P_j)\le2a_j/3$, with an interior ball inherited from $P_0$. At stage $j$ the limit is within $2\delta_*$ of its reference $S$. Thus all its primal and polar exposed faces have diameter at most $2^{-j}$ for all $j$. Their being singletons proves strict convexity of both $K$ and $K^\circ$ and hence smoothness of $K$: two distinct supporting normals at a boundary point would give two points in one exposed face of $K^\circ$.

Given a decomposition $K=L+M$, the summand lemma uses the same fixed width ratio $\alpha$ at every stage and supplies $d_H(L,t_j+\alpha K)\le2^{-j}$. The translations $t_j$ are bounded; a convergent subsequence gives $L=t+\alpha K$. Subtracting support functions gives $M=-t+(1-\alpha)K$. Therefore the specified $K$ is indecomposable.

# AI Usage

OpenAI Dot developed the finite normal-rigidity estimate, the cap bounds, and the deterministic construction with a Hausdorff error bound. No numerical experiment is used as proof.

# AI Reviewers

An independent OpenAI reviewer checked the original questions, the summand estimate and the width normalization, and the geometric approximation, polarity and convergence arguments.





Goodey, Paul. 2009. “Indecomposable Bodies.” Problem 3 in *Open Problem Session*, Banach Center Publications 84. <https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=2>.





Lahr, Patrick, and Axel Niemeyer. 2025. “Extreme Points in Multi-Dimensional Screening.” <https://arxiv.org/abs/2412.00649>.





Schneider, Rolf. 2014. *Convex Bodies: The Brunn–Minkowski Theory*. Second expanded. Cambridge University Press. <https://doi.org/10.1017/CBO9781139003858>.





Weil, Wolfgang. 2006. “Strictly Convex Indecomposable Bodies.” Problem 8 in *Recent Trends in Convex and Discrete Geometry*, AMS Special Session, San Antonio. <https://math.gmu.edu/~vsoltan/SanAntonio_06.pdf#page=13>.




