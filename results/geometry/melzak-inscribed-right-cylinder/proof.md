# Statement

A right cylinder is a convex body congruent to a Cartesian product of an interval and an $(n-1)$-dimensional convex body. The base need not be circular, but the interval must be perpendicular to its base plane. For a convex body $K$, let $C(K)$ be a largest-volume right cylinder contained in $K$. After stating a lower bound of order $n^{-1}$, Melzak asked (Melzak 1965):

> “Can this be improved to $\mathrm{vol}\,C(K)/\mathrm{vol}\,K\geq c_2n^{-a},\ a<1$?” *Melzak, Problem 38, p. 572 (1965)*



**Theorem 1**. *For every $n\geq2$, $$\frac{4}{25\sqrt{5n}}\ \leq\
 \inf_{K\subset\mathbb R^n}
 \frac{\mathrm{vol}\,C(K)}{\mathrm{vol}\,K}
 \ \leq\ \frac{8}{\sqrt n},$$ where the infimum is over convex bodies of dimension $n$. Thus the smallest admissible exponent in Melzak’s question is $1/2$.*



# A right cylinder in every convex body

Translate $K$ to its centroid and choose an orthonormal eigenbasis $e_1,\ldots,e_n$ for the covariance matrix of its uniform probability. Scale diagonally in that basis to obtain $L$ whose uniform probability $X$ has covariance $I$. Reversing this diagonal map preserves orthogonality of a coordinate axis to its perpendicular hyperplanes, so it sends any right cylinder in one of these directions back to a right cylinder of the same volume fraction.

First, the unit ball lies inside $L$. For any unit $u$, put $h=h_L(u)$ and $Y=h-u\cdot X$. The survival function $S(t)=\Pr(Y\geq t)$ for $t\geq0$ is log-concave by Brunn–Minkowski applied to the defining caps, and $S(0)=1$. For $s,t\geq0$, concavity of $\log S$ at the intermediate positions $s,t$ in $[0,s+t]$ gives $S(s+t)\leq S(s)S(t)$; this is automatic if $S(s+t)=0$. Therefore $$\frac{\mathbb EY^2}{2}
 =\int_0^\infty\!\!\int_0^\infty S(s+t)\,ds\,dt
 \leq (\mathbb EY)^2=h^2 .$$ Since $\operatorname{Var}(Y)=1$, this proves $h\geq1$.

Write $V=\mathrm{vol}\,L$, $S_L$ for surface area and $P_i$ for the $(n-1)$-volume of the orthogonal projection onto $e_i^\perp$. The first volume formula gives $S_L\leq nV$ because $h_L\geq1$. Cauchy’s projection formula and $\sum_i|\nu\cdot e_i|\leq\sqrt n$ for each unit outer normal give (Schneider 2014) $$\sum_i P_i=\frac12\int_{\partial L}\sum_i|\nu\cdot e_i|\,dA
 \leq\frac{\sqrt n}{2}S_L .$$ Choose a coordinate direction $e$ with corresponding projection volume $P\leq \sqrt n\,V/2$.

Let $\ell=2V/(5P)$ and $J=L\cap(L-\ell e)$. On each line parallel to $e$, intersecting its interval in $L$ with the translated interval loses at most $\ell$ in length. Integration over the projection of $L$ gives $\mathrm{vol}\,J\geq V-\ell P=3V/5$. Chebyshev’s inequality for $e\cdot X$ shows that the slab $|x\cdot e|\leq\sqrt 5$ contains all but at most $V/5$ of $L$, hence at least $2V/5$ of $J$. By Fubini, some section $F$ of $J$ perpendicular to $e$ has $(n-1)$-volume at least $V/(5\sqrt 5)$. For every $x\in F$, both $x$ and $x+\ell e$ belong to $L$. Thus $F+[0,\ell]e\subset L$, by convexity, and the cylinder has volume at least $$\frac{\ell V}{5\sqrt5}\ \geq\ \frac{4V}{25\sqrt{5n}}.$$ Undoing the diagonal scaling proves the lower estimate.

# Stretched simplices force the exponent

Let $N=n+1$, $E=\mathbf 1^\perp\subset\mathbb R^N$, and $$\Delta=\{x\in\mathbb R^N:x_i\geq0,\ \sum_i x_i=1\},
 \qquad \Delta_0=\Delta-\mathbf1/N.$$ Choose an orthonormal basis $u_1,\ldots,u_n$ of $E$ with every ambient coordinate of every $u_i$ bounded in absolute value by $B=\sqrt{2/N}$. The normalized real discrete Fourier basis without the constant vector has this property: use sines and cosines, and the normalized alternating vector when $N$ is even. Set $\tau=1/(16N^2)$; choose the positive definite operator $M$ with eigenvectors $u_i$ and eigenvalues $\tau^i$, and put $A=M^{1/2}$, $K=A\Delta_0$.

Consider any right cylinder $D+[0,1]y\subset K$, where $y\ne0$ and the base $D$ is perpendicular to $y$. Its preimage has axis $v=A^{-1}y$ and base $A^{-1}D$ in a hyperplane normal to $w=A^\top y=Mv$. Its perpendicular height is $(w\cdot v)/\|w\|_2$. The preimage base lies in $\Delta_0\cap(\Delta_0-v)$. Writing $m=\sum_i(-v_i)_+=\|v\|_1/2$ in ambient simplex coordinates, this overlap is a translate of $(1-m)\Delta_0$ for $m<1$: in the uncentered coordinates its constraints are exactly $x_i\geq(-v_i)_+$, $\sum_i x_i=1$. If $m\geq1$ the overlap has zero volume and cannot contain a nondegenerate such cylinder. Its relative volume is consequently at most $$\frac{w\cdot v}{\|w\|_2}(1-m)^{n-1}
 \max_{t\in\mathbb R}
 \frac{\mathrm{vol}_{n-1}\!\left(\Delta_0\cap
 \{x:(w/\|w\|_2)\cdot x=t\}\right)}
 {\mathrm{vol}\,\Delta_0}.
 \tag{1}$$ The volume fraction is unchanged by applying $A$.

#### Sections of the simplex.

The maximum section-to-volume ratio in (1) is the maximum density of the projection of a uniform point of $\Delta_0$. For a uniform point $Z$ of $\Delta$, the simplex above $Z_i=t$ is homothetic, so $\Pr(Z_i\geq t)=(1-t)^{N-1}$ for $0\leq t\leq1$. Thus $\mathbb EZ_i^2=2/[N(N+1)]$. Using exchangeability and $\sum_i Z_i=1$ gives $\mathbb EZ_iZ_j=1/[N(N+1)]$ for $i\ne j$. Every unit direction in $E$ then has variance $\sigma^2=1/[N(N+1)]$. The projection density is log-concave by Brunn–Minkowski for sections.

For completeness, a bounded log-concave probability density $f$ with maximum $L_0$ at a mode and variance $\sigma^2$ satisfies $L_0\leq\sqrt2/\sigma$. Move the mode to zero, and let $p_+$ and $p_-$ be the masses of its two halves. For $s,t\geq0$ with $f(t)>0$, the concavity of $\log f$ yields $f(t+s)/f(t)\leq f(s)/L_0$, with density zero off the support. For the positive-half tail $S_+(t)=\int_t^\infty f$, this gives $S_+(t)\leq p_+f(t)/L_0$. Integrating the differential inequality $S_+'=-f\leq-(L_0/p_+)S_+$ gives $S_+(t)\leq p_+\exp(-L_0t/p_+)$; the negative half is identical, and zero-mass halves are omitted. The second moment about the mode is at most $2(p_+^3+p_-^3)/L_0^2\leq2/L_0^2$, which bounds the variance. In our application the section density attains its maximum by upper semicontinuity of sections of a compact convex body. Hence the section ratio in (1) is at most $\sqrt{2N(N+1)}$.

#### The angle constraint.

The quantity $$R_M(v)=\frac{v\cdot Mv}{\|Mv\|_2\,\|v\|_1}$$ is unchanged by positive scaling of $v$. Normalize $\|v\|_2=1$ and write $a_i$, $b_i$ for the coordinates of $v$ and $Mv/\|Mv\|_2$ in the $u_i$ basis. Take the first $k$ with $|a_k|\geq\sqrt\tau$, which exists because $n\tau<1$. In $\sum_i a_i b_i$, the contribution from $i<k$ is at most $\sqrt{n\tau}$ by Cauchy–Schwarz, and that from $i>k$ is at most $$\|(b_i)_{i>k}\|_2\leq
 \frac{\tau^{k+1}}{\tau^k|a_k|}\leq\sqrt\tau .$$ The $k$th term is at most $|a_k|\leq B\|v\|_1$. Since $\|v\|_1\geq1$, $$R_M(v)\leq B+(\sqrt n+1)\sqrt\tau <2/\sqrt N.$$ The height factor in (1) is $2mR_M(v)$. Now $m(1-m)^{n-1}\leq1/n$ on $[0,1]$, by maximizing at $m=1/n$. Substitution into (1) bounds the volume fraction of every physical right cylinder in $A\Delta_0$ by $$\frac{2}{n}\,\frac{2}{\sqrt N}\,\sqrt{2N(N+1)}
 =\frac{4\sqrt{2(n+2)}}n\leq\frac8{\sqrt n}.$$ This proves the upper estimate.

# Related Work

Macbeath’s double-cone construction (Macbeath 1951, sec. 4, proof of Lemma 8) gives the earlier order $n^{-1}$: take the coordinate direction along a diameter so that the two homothetic cross-sections in that construction differ by a perpendicular translation. Gritzmann’s generalized cylinders have fibres of equal length but not necessarily the same two endpoint levels; they need not even be convex (Gritzmann 1985; Wang and Xue 2025). Such results do not give a right cylinder in Melzak’s sense. The estimates here address the ordinary, arbitrary-base right cylinder, not a circumscribed or oblique one.

# AI Usage

OpenAI Dot developed the proof, combining a diagonal covariance normalization and a projection–overlap argument for the lower bound with the exact simplex overlap and a Fourier-coordinate bound for the upper bound. The proof is analytic and uses no computer-assisted case check.

# AI Reviewers

An independent OpenAI reviewer checked the original cylinder definition, the normalized lower estimate and its constants, and the upper bound’s simplex overlap, density estimate, and uniform eigenbasis argument.





Gritzmann, Peter. 1985. “Lattice Covering of Space with Symmetric Convex Bodies.” *Mathematika* 32 (2): 311–15. <https://doi.org/10.1112/S0025579300011086>.





Macbeath, A. M. 1951. “A Compactness Theorem for Affine Equivalence-Classes of Convex Regions.” *Canadian Journal of Mathematics* 3: 54–61. <https://doi.org/10.4153/CJM-1951-008-7>.





Melzak, Z. A. 1965. “Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 8 (5): 565–73. <https://doi.org/10.4153/CMB-1965-040-x>.





Schneider, Rolf. 2014. *Convex Bodies: The Brunn–Minkowski Theory*. 2nd ed. Cambridge University Press. <https://doi.org/10.1017/CBO9781139003858>.





Wang, Jun, and Fei Xue. 2025. “On Lattice Coverings by Several Classes of Convex Bodies.” arXiv:2505.07369v1. <https://arxiv.org/html/2505.07369v1>.




