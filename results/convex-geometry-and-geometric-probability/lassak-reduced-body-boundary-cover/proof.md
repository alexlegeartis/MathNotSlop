# The questions

Let $U$ be the closed unit ball of a real normed plane, let $h_C$ denote the support function of a convex body $C$, and use an auxiliary Euclidean scalar product. Its width in direction $u$ is the distance, in the given norm, between opposite supporting lines with normal $u$. Thus $$w_C(u)=\frac{h_C(u)+h_C(-u)}{h_U(u)},\qquad
 \Delta(C)=\min_{|u|_2=1}w_C(u).$$ A convex body $R$ is *reduced* if every proper convex subbody has thickness strictly less than $\Delta(R)$.

Lassak (Lassak 2003), p. 559, conjectured in the Euclidean plane that $R$ is covered by a disk of radius $\Delta(R)$ centered on $\partial R$. Fabińska (Fabińska 2009) proved this for Euclidean reduced polygons and, in the Remarks on p. 854, recorded Lassak’s then-unpublished generalization to any normed plane. The first question is restated as Problem 4 of Lassak–Martini (Lassak and Martini 2011).

**Theorem 1**. *For every reduced convex body $R$ in any real normed plane, $$\min_{p\in\partial R}\max_{z\in R}\|p-z\|=\Delta(R).$$ In particular, both conjectures hold.*

# Farthest points and the cyclic order

**Lemma 1**. *Let $C$ be a convex body in a normed plane and let $X:\mathbb R\to\partial C$ be a continuous, weakly counterclockwise parametrization of period $2T$, covering the boundary once per period (pauses allowed). Then for some $t$, $X(t+T)$ is a farthest point of $C$ from $X(t)$. In particular, $$\min_{p\in\partial C}\max_{z\in C}\|p-z\|
 \ \le\ \max_t\|X(t)-X(t+T)\|.$$*

*Proof.* First suppose $C$ and the norm unit ball are strictly convex, and $X$ is injective modulo $2T$. Select any lifted farthest parameter $q(t)\in(t,t+2T)$. All such selections are nondecreasing. Indeed, if $t<t'$ and $q(t')<q(t)$, the distinct points $$A=X(t),\quad B=X(t'),\quad D=X(q(t')),\quad E=X(q(t))$$ are in that cyclic order. Their diagonals $AD$ and $BE$ intersect internally at $z$. The strict triangle inequality yields $$\|A-D\|+\|B-E\|>\|A-E\|+\|B-D\|,$$ contradicting the farthest choices of $D$ and $E$. This is the continuous version of the convex polygon distance-matrix inequality used in (Aggarwal et al. 1987).

Choose a diameter pair $X(a),X(b)$ with $a<b\le a+T$, interchanging the labels and taking suitable lifts if necessary. The two points are mutually farthest. If $b=a+T$ we are done; otherwise take $q(b)=a+2T$ and $q(a+2T)=b+2T$. The difference $q(t)-t$ is greater than $T$ at the first parameter and smaller at the second. Bisect the interval, making an arbitrary farthest selection at each midpoint. Unless an equality has already been found, maintain endpoints $l<r$ with $q(l)-l>T>q(r)-r$. Monotonicity gives $$l+T<q(l)\le q(r)<r+T.$$ At the limiting parameter $t$ both farthest parameters converge to $t+T$. The farthest-point relation is closed, proving the claim.

For the general case translate $0$ into $\operatorname{int}C$, let $g$ be the gauge of $C$, and set $$C_\varepsilon=\{x:g(x)+\varepsilon|x|_2\le1\},
 \qquad \|x\|_\varepsilon=\|x\|+\varepsilon|x|_2.$$ Both the body and the new norm unit ball are strictly convex by strictness of the Euclidean triangle inequality off common rays. If $\alpha(t)$ is the nondecreasing polar-angle lift of $X(t)$, set $\alpha_\varepsilon(t)=(1-\varepsilon)\alpha(t)+\varepsilon\pi t/T$ for $0<\varepsilon<1$. Let $X_\varepsilon(t)$ be the boundary point of $C_\varepsilon$ with this angle. It is a genuine cyclic parametrization and converges uniformly to $X$ on one period, since the radial functions $1/(g(u)+\varepsilon)$ converge uniformly. Apply the strict case and pass to a subsequence of parameters modulo $2T$. The farthest inequalities pass to the limit for every parameter, and the maximal distance over a convex body equals that over its boundary. No approximation preserving reducedness is needed. ◻

# Synchronizing the reduced boundary

Write $\Delta=\Delta(R)$, $u(\theta)=(\cos\theta,\sin\theta)$, and $D=R-R$. By the width definition, $\Delta U\subset D$. The active set $$E=\{\theta:h_D(u(\theta))=\Delta h_U(u(\theta))\}$$ is nonempty, closed and $\pi$-periodic.

A thickness chord at an active direction joins the two opposite supporting lines and has norm length $\Delta$. Let $A(\theta)$ and $A(\theta+\pi)$ be the segments of all thickness-chord endpoints on those lines. These are the two bases of the thickness-chord trapezium in the terminology of Fabińska–Lassak (Fabińska and Lassak 2007). They may be singletons. Write $F_C(u)$ for the support face of $C$ with normal $u$. Every vector of $F_{\Delta U}(u)$ belongs to $D$, and support equality forces any representing difference to use the opposite support faces of $R$. Thus $$F_{\Delta U}(u)\subset A(\theta)-A(\theta+\pi).$$ By Corollary 4 of (Fabińska and Lassak 2007), the lengths of the two bases sum to the length of $F_{\Delta U}(u)$ (the singleton case also follows from their Corollary 2). All lengths can be measured Euclideanly because the segments are parallel. The difference segment therefore has exactly this length and $$A(\theta)-A(\theta+\pi)=F_{\Delta U}(u).
 \tag{1}$$ In particular any pair chosen from the two bases has distance $\Delta$. This avoids assuming a unique thickness chord in a nonsmooth norm.

At an active $\theta$, traverse both bases in counterclockwise boundary order, interpolating from their first to last points with the same parameter $\lambda\in[0,1]$. At a gap $(\theta_1,\theta_2)$ in $E$, the basic theorem on p. 77 of (Fabińska and Lassak 2007) says that the boundary arcs from the last base point at $\theta_1$ to the first at $\theta_2$, and the corresponding arc in the opposite directions, are straight segments. The gap lengths are strictly less than $\pi$: otherwise the sole active strip direction would have to support every boundary point, by their Corollary 8, an impossibility. Interpolate along these two straight segments with the same fraction $(\theta-\theta_1)/(\theta_2-\theta_1)$. Their endpoint differences have norm $\Delta$ by (1), so every interpolated difference has norm at most $\Delta$.

We give a synchronized parametrization, taking account of possibly infinitely many gaps or nondegenerate active bases. Use a counterclockwise Euclidean boundary arclength lift, with perimeter $P$. Let $x_-(\theta),x_+(\theta)$ be the arclengths of the first and last base points, respectively, at active angles, and the common interpolated arclength on each gap. The supporting faces advance in boundary order with normal angle. Hence these lifts can be chosen nondecreasing, with $x_+(\theta)\le x_-(\theta')$ for $\theta<\theta'$ and increment $P$ under $\theta\mapsto\theta+2\pi$.

The left and right limits at every angle are exactly $x_-$ and $x_+$, respectively. On gaps or at gap endpoints this follows from interpolation. At an active angle approached by active directions from below, any supported-point limit is the first point of the full face: for $p\in F_R(u)$ and supported points $a_i$ with $u_i=\cos\delta_i\,u-\sin\delta_i\,Ju$, $\delta_i\downarrow0$, the inequalities $u\cdot(a_i-p)\le0$ and $u_i\cdot(a_i-p)\ge0$ imply $(Ju)\cdot(a_i-p)\le0$. Passing to the limit proves the assertion. Taking convergent companion endpoints shows that the limit is an endpoint of a thickness chord, hence in the base. From above the reverse inequalities give the last base point. Sequences through accumulating gaps are squeezed between their bracketing active endpoints; a fixed adjacent gap is already handled by interpolation. Thus there are no other jumps.

Set $x(\theta,\lambda)=(1-\lambda)x_-(\theta)+\lambda x_+(\theta)$, and define $$s=\theta+x(\theta,\lambda)+x(\theta+\pi,\lambda).
 \tag{2}$$ For fixed $\theta$ this fills an interval; the intervals strictly increase with $\theta$ thanks to the first term in (2). The one-sided limits just proved imply they cover $\mathbb R$ with no holes. If the interval is a point, both arclengths are independent of $\lambda$. Thus $X(s)$, the boundary point of arclength $x(\theta,\lambda)$, is well defined, continuous and weakly counterclockwise. Under the shift $\theta\mapsto\theta+\pi$ with the same interpolation parameter, (2) increases by $T=\pi+P$; under the double shift $X$ covers the boundary once. It follows from the coupled interpolations that $$\|X(s)-X(s+T)\|\le\Delta
 \qquad(s\in\mathbb R).$$

The lemma gives a boundary point $p$ with $\max_{z\in R}\|z-p\|\le\Delta$. Conversely for any boundary point $p$, choose a supporting normal $u$ and an opposite supported point $z$. Then $$\Delta h_U(u)\le h_D(u)=u\cdot(p-z)
 \le h_U(u)\|p-z\|.$$ This proves the reverse bound and the theorem.

# Scope and related work

The 2009 polygon theorem is an important predecessor; the present argument also covers nonpolygonal bodies and arbitrary norms, including polyhedral norms. The structural input is the known 2007 butterfly theorem and its corollaries, not a new description of reduced bodies. The 2012 approximation result (Lassak 2012) uses circular arcs and butterfly arms rather than reduced polygons. Analogous boundary-cover results for spherical polygons and ordinary hyperbolic polygons were obtained by Musielak (2023) and Sagmeister (2025); they concern different metrics. Targeted subsequent literature searches and the available solved-problem index did not reveal an earlier full affirmative answer to the two conjectures. No absolute priority claim is made. We do not address the separate circumradius question in (Fabińska 2009) or higher-dimensional or curved ambient spaces.

# AI Usage

OpenAI Dot identified the two questions, developed the continuous farthest-point and synchronized-parametrization argument, screened the literature and drafted the note.

# AI Reviewers

An independent OpenAI reviewer checked the full mathematical proof and the primary structural source, including the crossing inequality, strict approximation, active-face difference identity, angular-gap structure, completed-graph parametrization and exact radius lower bound. No formal verification is claimed.

## References

Aggarwal, Alok, Maria Klawe, Shlomo Moran, Peter Shor, and Robert Wilber. 1987. “Geometric Applications of a Matrix-Searching Algorithm.” *Algorithmica* 2: 195–208. <https://hcsoso.github.io/teaching/topology-f21/papers/SMAWK.pdf>.

Fabińska, Ewa. 2009. “Covering a Reduced Polygon by a Disk.” *Demonstratio Mathematica* 42 (4): 851–55. <https://doi.org/10.1515/dema-2009-0417>.

Fabińska, Ewa, and Marek Lassak. 2007. “Reduced Bodies in Normed Planes.” *Israel Journal of Mathematics* 161: 75–87. <https://doi.org/10.1007/s11856-007-0072-0>.

Lassak, Marek. 2003. “On the Smallest Disk Containing a Planar Reduced Convex Body.” *Archiv Der Mathematik* 80: 553–60. <https://doi.org/10.1007/s00013-003-4618-z>.

———. 2012. “Approximation of Bodies of Constant Width and Reduced Bodies in a Normed Plane.” *Journal of Convex Analysis* 19 (3): 865–74. <https://doi.org/10.68381/jca19045>.

Lassak, Marek, and Horst Martini. 2011. “Reduced Convex Bodies in Euclidean Space—a Survey.” *Expositiones Mathematicae* 29: 204–19. <https://doi.org/10.1016/j.exmath.2011.01.006>.

