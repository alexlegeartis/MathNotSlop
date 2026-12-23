# The question and the answer

[Problem 39, p. 572](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=8), of Melzak (Melzak 1965) fixes a diameter-one convex body $K$ in three dimensions, and asks about the infimum of the length of an arc whose convex hull approximates $K$ in Hausdorff distance. Specifically, it asks whether $L_K(\varepsilon)=c(K)\varepsilon^{-1/2}
+o(\varepsilon^{-1/2})$ always holds and, if so, how $c(K)$ is expressed in terms of integrated boundary curvatures.

For every convex body $K\subset\mathbb R^3$, with no diameter normalization needed, the answer is $$\lim_{\varepsilon\downarrow0}\sqrt{\varepsilon}\,L_K(\varepsilon)
   =\frac14\int_{\partial K}
          \sqrt{\min\{\kappa_1(x),\kappa_2(x)\}}\,d\mathcal H^2(x).
 \label{eq:main}$$ Here an arc is injectively parametrized; the curvatures are nonnegative, defined at almost every point from the Alexandrov second-order expansion of a local convex graph. The integral is finite and can be zero. The result is a leading asymptotic, not a formula at each positive tolerance.

For a ball of radius $R$, <a href="#eq:main" data-reference-type="eqref" data-reference="eq:main">[eq:main]</a> is $\pi R^{3/2}$. Melzak’s printed ball coefficient $\pi$, attributed there to a private communication of E. Strauss, thus agrees with the unit-radius convention; for the diameter-one normalization used to state the problem, it scales to $\pi/(2\sqrt2)$. We have not seen the private communication and make no claim about its conventions. The result of Ghomi and Wenk (Ghomi and Wenk 2024) concerns a shortest closed curve whose hull contains a sphere, without the upper Hausdorff constraint that forces the length here to grow as the error tends to zero.

# A regular parameter surface for arbitrary bodies

Let $\mathbb B$ be the unit ball, $M=\partial(K+\mathbb B)$, and $\nu(z)$ its outer unit normal. If $\pi_K$ is nearest point projection, then $X(z)=\pi_K(z)=z-\nu(z)$ on $M$. The gradient of the distance from $K$ outside $K$ is its unit radial projection residual. The projection residual $z-\pi_K(z)$ is 1-Lipschitz by firm nonexpansiveness. The distance-one level is therefore $C^{1,1}$, and $\nu$ on it is 1-Lipschitz. Every supporting unit normal of $K$ occurs in this construction. We use six square charts given by radial projection onto $M$ from the faces of a cube about an interior point. They are $C^{1,1}$ and bi-Lipschitz, overlap only along their boundaries, and extend locally across those boundaries. Indeed the scalar product of the centered radial vector with the normal is at least the centered inradius, so the radial implicit function is uniformly transverse.

In a chart $z=Z(w)$ also write $X(w)=X(Z(w))$ and $\nu(w)=\nu(Z(w))$. At a point of differentiability put $$T=DZ,\qquad S=D\nu|_{T_zM},\qquad
   B=(I-S)T,\qquad Q=T^{\mathsf T}(S-S^2)T.$$ We have $B=D(X\circ Z)$ and $0\le S\le I$: the shape operator of a convex $C^{1,1}$ surface is symmetric positive semidefinite a.e., and the Lipschitz bound gives the upper inequality. Define the support defect $D(w,v)=(X(w)-X(v))\cdot\nu(w)$. The supporting inequalities at both $w$ and $v$, and the chart Lipschitz bounds, give $$0\le D(w,v)\le C|w-v|^2,\qquad
 D(w,v)\le D(e,v)+C\bigl(|w-e|^2+|w-e|\,|e-v|\bigr).
 \label{eq:contactlip}$$ For the second inequality, subtract $D(e,v)$ and use $D(w,e)+(X(e)-X(v))\cdot(\nu(w)-\nu(e))$. At almost every $w$, $$D(w,w+h)=\tfrac12 h^{\mathsf T}Q(w)h+o(|h|^2).
 \label{eq:contact}$$ To see this, integrate $\nu(w+th)\cdot DZ(w+th)h=0$ along the segment. This gives $\nu(w)\cdot(Z(w+h)-Z(w))
=-\tfrac12(D\nu\,h)\cdot(Th)+o(|h|^2)$. Moreover $\nu(w)\cdot(\nu(w+h)-\nu(w))
=-|\nu(w+h)-\nu(w)|^2/2$. Substituting $X=Z-\nu$ proves <a href="#eq:contact" data-reference-type="eqref" data-reference="eq:contact">[eq:contact]</a>.

For $\eta>0$ define $$f_\eta(B,Q)=\min_{|u|=1}|Bu|
            \sqrt{\frac{\det(Q+\eta I)}
                         {u^{\mathsf T}(Q+\eta I)u}},
 \qquad f(B,Q)=\lim_{\eta\downarrow0} f_\eta(B,Q).$$ For positive definite $Q$ the limit is the same expression at $\eta=0$. For rank-one $Q$ choose a direction $u$ with $u^{\mathsf T}Qu>0$ to see that $f=0$; for $Q=0$ the factor is $\sqrt\eta$. With eigenvalues $s_1,s_2$ of $S$ and $a_i=1-s_i$, a diagonal calculation yields $$f(B,Q)
   = J_2Z\min\{a_1\sqrt{s_2a_2},a_2\sqrt{s_1a_1}\}.
 \label{eq:eigen}$$ For example, when $Q>0$, change direction from $u$ to the tangent vector $Tu$. In an orthonormal tangent frame the two forms are diagonal, with entries $a_i^2$ and $s_ia_i$. The minimum of their quotient is attained on a coordinate axis; the determinant factor contributes $J_2Z\sqrt{s_1a_1s_2a_2}$. The formula is zero in the singular cases, as above.

The map $X:M\to\partial K$ is onto, and a point of $\partial K$ with unique normal has just one preimage. Almost every point of $\partial K$ has unique normal. The area formula for the Lipschitz map $X$ therefore gives $$\int_M g(X(z))\det(I-S(z))\,d\mathcal H^2(z)
    =\int_{\partial K} g\,d\mathcal H^2$$ for every nonnegative measurable $g$. At an Alexandrov point $x$ with finite second-order graph expansion, the nearby subgradients have the first-order expansion given by that Hessian. Indeed, at a base displacement $h$, compare each component with the forward and backward difference quotients with step $\theta |h|$. The quadratic expansion bounds the error after division by $|h|$ by $O(\theta)+o(1)/\theta$; take $h\to0$, then $\theta\downarrow0$. This works for every choice of subgradient. Thus the corresponding graph normals have linear differential given by the generalized shape operator $A$ at $x$. At a differentiability point $z$ with $X(z)=x$, the relation of these normals with $\nu$ gives $S=A(I-S)$. Where $\det(I-S)>0$, the principal curvatures at $x$ are accordingly $s_i/a_i$. The preimage of the null set of exceptional $x$ contributes zero Jacobian almost everywhere by the area formula, and <a href="#eq:eigen" data-reference-type="eqref" data-reference="eq:eigen">[eq:eigen]</a> vanishes wherever that Jacobian is zero. Consequently $$\sum_{\mathrm{charts}}\int f(B,Q)\,dw
    =\int_{\partial K}\sqrt{\min_i\kappa_i}\,d\mathcal H^2.
 \label{eq:area}$$ Finiteness also follows immediately from <a href="#eq:eigen" data-reference-type="eqref" data-reference="eq:eigen">[eq:eigen]</a> and compactness of $M$.

# The upper bound

A compact path $\gamma$ is admissible in both directions of the Hausdorff inequality if it lies in $K+\varepsilon
\mathbb B$ and for every unit $n$ some point of $\gamma$ has $n$-support loss at most $\varepsilon$. We first construct a path without requiring injectivity, and set $\delta=\sqrt\varepsilon$.

Fix $\eta>0$ and $0<\tau<1/4$. Partition the charts into finitely many squares $R$, on each using constants $B_R,Q_R$ approximating $B,Q$ in $L^1$, with $Q_R\ge0$. Dyadic averages do this arbitrarily accurately. Let $E_R\subset R$ consist of points where $\|Q-Q_R\|\le\eta/2$ and the remainder in <a href="#eq:contact" data-reference-type="eqref" data-reference="eq:contact">[eq:contact]</a> is bounded by $(\eta/4)|h|^2$ for all $|h|$ below a common fixed threshold. The total area $\mu=\sum_R|R\setminus E_R|$ can be made arbitrarily small, first by the $L^1$ approximation and then by lowering the threshold. For the latter, the sets satisfying the estimate at all sufficiently small scales exhaust the differentiability set. The test is measurable, since small displacements can be tested on a countable dense set.

Write $M_R=Q_R+\eta I$, take $u$ realizing the minimum for $f_\eta(B_R,Q_R)$, and let $e$ be its perpendicular. In $R$, scan lines parallel to $u$ with spacing $$w_R=4\sqrt{1-\tau}\,\delta\,\sqrt{e^{\mathsf T}M_R^{-1}e}.$$ Enlarge $R$ by $C_\eta\delta$ when taking the scan segments. Trace them on $K+\varepsilon\mathbb B$ by $Y_\varepsilon(v)=X(v)+\varepsilon\nu(v)$. The nearest line to any $w\in E_R$ meets the ellipse $(v-w)^{\mathsf T}M_R(v-w)\le4(1-\tau)\delta^2$, since the half-width of this ellipse is $w_R/2$ in direction $e$. Its point of intersection $v$ is within $2\delta/\sqrt\eta$ and is therefore in the enlarged square. By <a href="#eq:contact" data-reference-type="eqref" data-reference="eq:contact">[eq:contact]</a>, $D(w,v)\le 2(1-\tau)\varepsilon$. As $\nu(w)\cdot\nu(v)=1-O_\eta(\varepsilon)$, the actual support loss at $Y_\varepsilon(v)$ is no greater than $(1-2\tau)\varepsilon+O_\eta(\varepsilon^2)$. In fact every parameter within $c_{\eta,\tau}\delta$ of $E_R$ is covered to tolerance $\varepsilon$ by the same segments. Apply <a href="#eq:contactlip" data-reference-type="eqref" data-reference="eq:contactlip">[eq:contactlip]</a> with $e$ there replaced by the nearby good parameter; its bound is $O_\eta(c_{\eta,\tau}\varepsilon+c_{\eta,\tau}^2\varepsilon)$, and the normal dot product at the perturbed point still differs from 1 by $O_{\eta,\tau}(\varepsilon)$. Choose the halo constant small enough to use the strict slack, and for a nonattained distance take a good point within twice that distance.

It remains to cover all other parameters, even if the bad set used to construct the scans is dense. Partition each $R$ into equal small square cells of side between $\alpha\delta/2$ and $\alpha\delta$ for a fixed sufficiently small $\alpha>0$. Every cell meeting the uncovered set is entirely outside $E_R$ if its diameter is smaller than the halo radius. There are at most $N_R\le C_\alpha |R\setminus E_R|/\delta^2$ such cells. A representative in each covers its whole cell by <a href="#eq:contactlip" data-reference-type="eqref" data-reference="eq:contactlip">[eq:contactlip]</a> and the normal dot product, for $\alpha$ small. In the coordinate square one can visit these representatives by a path of length at most a constant times $\operatorname{side}(R)(1+\sqrt{N_R})$. To see this, partition into $\lceil\sqrt{N_R}\rceil$ strips, visit the points monotonically in height in each strip, reverse the height order on alternate strips, and connect through the strip ends. The vertical cost is bounded by a constant times the number of strips times the side, and the horizontal cost by a constant times the side times $1+N_R/\lceil\sqrt{N_R}\rceil$; the empty case costs zero. Mapping by the uniformly Lipschitz $Y_\varepsilon$ preserves the bound up to a constant. Summing by Cauchy–Schwarz, the scaled cost $\delta$ times the correction length is $O_{\eta,\tau}(\sqrt\mu)+o(1)$.

For the length of the scans, average over the phase of the equally spaced lines. By Fubini, absolute continuity on almost every line, and the length formula, the average is exactly $$\frac1{w_R}\int_{\text{enlarged }R}
                    |DY_\varepsilon(v)u|\,dv .$$ Choose a phase with length no more than this average up to an arbitrarily small error. Connect neighboring scans by alternating their orientations. Endpoints on each side run monotonically along a boundary chain of the enlarged square, so the sum of connector lengths is at most a constant times the perimeter, by the Lipschitz bound. Use straight chords within $K+\varepsilon\mathbb
B$ for these connectors and for joining the finitely many scan and correction paths. Their scaled cost tends to zero at fixed partition. The contribution from the enlargements also tends to zero after scaling. Since $DY_\varepsilon=B+\varepsilon D\nu$, and $$\frac1{\sqrt{e^{\mathsf T}M_R^{-1}e}}
      =\sqrt{\frac{\det M_R}{u^{\mathsf T}M_Ru}}
      \le\sqrt{\|M_R\|},$$ the upper limit of the scaled length constructed is at most $$\frac{1}{4\sqrt{1-\tau}}\sum_R |R| f_\eta(B_R,Q_R)
           +O_\eta\!\left(\sum_R\int_R\|B-B_R\|\right)
           +O_{\eta,\tau}(\sqrt\mu).$$ At fixed $\eta,\tau$, let both approximation errors tend to zero; $f_\eta$ is continuous on the bounded coefficient range. Then let $\eta\downarrow0$ using the bound $\|B\|\sqrt{\|Q+\eta I\|}$ for dominated convergence, and let $\tau\downarrow0$. By <a href="#eq:area" data-reference-type="eqref" data-reference="eq:area">[eq:area]</a>, this gives the upper bound in <a href="#eq:main" data-reference-type="eqref" data-reference="eq:main">[eq:main]</a> for paths.

For injective arcs, first build a path at tolerance $(1-\sigma)\varepsilon$, where $0<\sigma<1$. Inscribed polygonal approximation preserves length from above and approximates its trace uniformly. A sufficiently small perturbation of the finitely many vertices in general position in $\mathbb R^3$ makes it an injective polygonal arc (nonadjacent segments cannot meet when their four endpoints are not coplanar). The length increase can be arbitrarily small. The Hausdorff distance of the convex hulls is bounded by that of the traces, so use the margin $\sigma\varepsilon$ for these changes. Sending $\sigma$ down to zero gives the stated upper bound.

# The lower bound

Fix $\eta>0$. At an Alexandrov point of positive smaller curvature, use local coordinates over a nearly tangent plane, where $K$ is locally below a concave graph $F$ of Lipschitz constant at most $\eta$. At any regular point this is possible by continuity of the normal there and upper semicontinuity of the support normal set nearby. On finitely many pairwise disjoint compact sets $E_i$ consisting of such points choose constant positive definite matrices $Q_i$ so that uniformly for all $x=(a,F(a))\in E_i$ and $b$ sufficiently near $a$, $$F(a)+\nabla F(a)\cdot(b-a)-F(b)
       \ge \tfrac12 (b-a)^{\mathsf T}Q_i(b-a).
 \label{eq:minor}$$ They can be chosen to capture the curvature integral arbitrarily accurately in the following sense. Cover the regular positive-curvature points by countably many such graph charts, disjointify the measurable pieces, exhaust by bounded positive Hessian eigenvalue ranges, and bin the Hessians $H=-D^2F$ into sufficiently small matrix balls. On each bin take $Q_i$ just below $H$ in the matrix order with a uniform strict gap, keep a subset with a uniform Taylor estimate small relative to the gap, and then pass to a compact subset by inner regularity. Only finitely many pieces are needed up to an arbitrarily small loss in the finite curvature integral <a href="#eq:area" data-reference-type="eqref" data-reference="eq:area">[eq:area]</a>. This makes $\sum_i\sqrt{\lambda_{\min}(Q_i)}
|\pi_i(E_i)|$ as close as desired to the corresponding integral of $\sqrt{\lambda_{\min}(H)}$ against horizontal area on these selected pieces; here $\pi_i$ is horizontal projection in chart $i$.

Every $x$ in such a compact set is the unique contact point of its supporting plane: a second contact would give a tangent boundary segment starting at $x$, contradicting positive curvature there. Uniformly on the compact sets, any point $y\in K+\varepsilon\mathbb B$ of support loss at most $\varepsilon$ at $x$ is consequently near $x$ for sufficiently small $\varepsilon$. Otherwise take convergent subsequences and use uniqueness of contact and the continuity of the normal along the compact set. In the local chart write $y=(b,t)$. A nearest point in $K$ is within distance $\varepsilon$ and has height at most the graph height there. The Lipschitz bound and Cauchy–Schwarz give $t\le F(b)+\varepsilon\sqrt{1+\eta^2}$. Support loss at $x$, after multiplying by the normalizing factor of its normal, gives $F(a)+\nabla F(a)\cdot(b-a)-t\le
\varepsilon\sqrt{1+\eta^2}$. Together with <a href="#eq:minor" data-reference-type="eqref" data-reference="eq:minor">[eq:minor]</a>, we get $$(b-a)^{\mathsf T}Q_i(b-a)
                   \le 4\varepsilon\sqrt{1+\eta^2}.$$ Thus $\pi_i(E_i)$ is covered by elliptical tubes about the projected arc pieces, of radius $r=2\delta(1+\eta^2)^{1/4}$ in the $Q_i$ metric.

For precision about splitting the path, take fixed disjoint open neighborhoods $V_i$ of the compact sets and smaller neighborhoods $W_i$ with positive distance from $V_i^c$. For small enough $\varepsilon$ all witnesses to $E_i$ occur in $W_i$. Use the components of the inverse image of $V_i$ in the curve parameter that meet $W_i$. Except for at most two endpoint components, each spends length at least $\operatorname{dist}(W_i,V_i^c)$, so there are $m_i=O_i(1+\ell)$ components, where $\ell$ is the total length. The sum of their lengths $\ell_i$ over all $i$ is at most $\ell$. One may use the closures of the component intervals in estimating tube area.

The area of the planar $r$-neighborhood of a connected rectifiable path of length $l$ is at most $2rl+\pi r^2$. For polygonal paths start from a disk and add each swept edge, whose new area is at most its width $2r$ times edge length. Approximate a rectifiable path by chords uniformly, allowing a vanishing increase of the radius. Apply this bound to each component after the linear map $Q_i^{1/2}$, which multiplies area by $\sqrt{\det Q_i}$ and length by at most $\sqrt{\lambda_{\max}(Q_i)}$. Hence $$\sqrt{\lambda_{\min}(Q_i)}\,|\pi_i(E_i)|
 \le 4\delta(1+\eta^2)^{1/4}\ell_i+O_i(\delta^2)m_i .$$ Sum, take the infimum, and let $\varepsilon\downarrow0$. The $m_i$ terms change the coefficient of $\ell$ by only $O(\delta^2)$ in this inequality.

Finally, on these graphs let $W=\sqrt{1+|\nabla F|^2}$ and $G=I+\nabla F\nabla F^{\mathsf T}$. The second fundamental form is $H/W$ and the first is $G$, so $H\ge W\min_i\kappa_i\,G\ge\min_i\kappa_i\,I$. The horizontal area is $d\mathcal H^2/W$, with $W\le\sqrt{1+\eta^2}$. Approximate the integral by the compact selections above and let $\eta\downarrow0$. Points of zero smaller curvature do not contribute. This proves the lower bound in <a href="#eq:main" data-reference-type="eqref" data-reference="eq:main">[eq:main]</a>.

# AI Usage

OpenAI Dot developed the parallel-surface contact formula, the scan construction and quantitative treatment of exceptional directions, and the matching lower bound from elliptical tubes. No numerical computation or formal proof checker was used.

# AI Reviewers

An independent OpenAI reviewer checked the full mathematical argument, including the treatment of nonregular points, the upper scan and correction costs, and the lower tube and endpoint estimates. The primary-source formulation and the unit-radius scaling were checked against the publisher scan.





Ghomi, Mohammad, and James Wenk. 2024. “Shortest Closed Curve to Contain a Sphere in Its Convex Hull.” *Bulletin of the London Mathematical Society* 56 (7): 2472–82. <https://doi.org/10.1112/blms.13066>.





Melzak, Z. A. 1965. “Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 8 (5): 565–73. <https://doi.org/10.4153/CMB-1965-040-x>.




