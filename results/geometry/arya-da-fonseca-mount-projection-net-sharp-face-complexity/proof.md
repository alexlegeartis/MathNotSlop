# Sharp face complexity of fixed projection-net polytopes (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For $d\ge4$, the standard exact nearest-projection constructions of outer and inner polytope approximations can have total face complexity $\Theta_d(\varepsilon^{-(d-1)\lfloor d/2\rfloor/2})$, even though they attain relative Hausdorff error $\varepsilon$ with only $O_d(\varepsilon^{-(d-1)/2})$ sample sites. For every prescribed sufficiently fine sphere net we construct uniformly fat input polytopes realizing this lower bound, which matches the upper-bound theorem for quasi-uniform nets. The proof uses a common family of exposing polynomials to realize cyclic-polytope incidences in the actual algorithm outputs. This gives a negative answer to the fixed-net complexity question of Arya, da Fonseca and Mount (2016).

## Question

Given a unit-diameter convex body $K\subset\mathbb R^d$, an $\varepsilon$-approximation is a polytope at Hausdorff distance at most $\varepsilon$ from $K$. In [Arya–da Fonseca–Mount (2016), §5, p. 18](https://arxiv.org/pdf/1604.01175v1#page=18), [Arya–da Fonseca–Mount (2017), §5, p. 869](https://cse.hkust.edu.hk/faculty/arya/pub/dcg17.pdf#page=21), the authors study its total number of faces of dimensions $0,\ldots,d-1$. They ask, referring to the simpler constructions of Dudley and Bronshteyn–Ivanov,

> Can we show that those simpler constructions also attain a low combinatorial complexity or find a counterexample?
>
> — [Arya–da Fonseca–Mount (2016), §5, p. 18](https://arxiv.org/pdf/1604.01175v1#page=18); [2017 journal version, p. 869](https://cse.hkust.edu.hk/faculty/arya/pub/dcg17.pdf#page=21).

The distinct existence question has since been solved: [R. Arya et al. (2022), Theorem 1.1 and §6](https://arxiv.org/abs/1910.14459v3) obtain optimal all-face complexity $O_d(\varepsilon^{-(d-1)/2})$ by a different construction and repose the question about the classical methods.

Here we consider precisely the projection methods described in the authors' 2016 presentation [Arya–da Fonseca–Mount, SoCG presentation (2016), pp. 5–9](https://pageperso.lis-lab.fr/guilherme.fonseca/polytopecomp_socg_slides.pdf#page=5) and their later article [Arya–da Fonseca–Mount (2018), §4, Fig. 4](https://arxiv.org/pdf/1807.00484v1#page=10). The lower bounds are worst-case statements for a net fixed independently of the body. They do not exclude an input-dependent choice of a more efficient net. The inner method is the modern unshifted projection-hull version of Bronshteyn–Ivanov, not the original shifted outer-hull construction.

## Statement

Let $S_R=\{q\in\mathbb R^d:\|q\|=R\}$, and call a finite set $Q\subset S_R$ a $\delta$-net if every point of $S_R$ is within Euclidean distance $\delta$ of $Q$. Write $B^n_1$ for the closed Euclidean unit ball in $\mathbb R^n$. For a compact convex body $K\subset B(0,R-1)$, write $P_K(q)$ for the unique nearest point of $q$ in $K$. Define
$$
\begin{aligned}
D_Q(K)&=\bigcap_{q\in Q}\{y:\langle q-P_K(q),y-P_K(q)\rangle\le0\},\\
I_Q(K)&=\operatorname{conv}\{P_K(q):q\in Q\}.
\end{aligned}
$$
Thus $D_Q(K)$ is Dudley's outer approximation, and $I_Q(K)$ is the inner projection hull. We use $O_d$, $\Omega_d$ and $\Theta_d$ for bounds with positive constants depending only on the fixed dimension.

**Theorem.**
Let $d\ge4$ and $k=\lfloor d/2\rfloor$. There is a fixed enclosing radius $R$, depending only on $d$, such that for every sufficiently small $\delta>0$ and every finite $\delta$-net $Q\subset S_R$, there exist convex polytopes $K_{\mathrm{out}},K_{\mathrm{in}}\subset B(0,R-1)$, both containing an origin-centred ball of positive dimension-dependent radius, with the following properties:

1. $D_Q(K_{\mathrm{out}})$ has $\Omega_d(\delta^{-(d-1)k})$ distinct $(d-k)$-faces;
1. $I_Q(K_{\mathrm{in}})$ has $\Omega_d(\delta^{-(d-1)k})$ distinct $(k-1)$-faces.

The two input polytopes may differ. After a constant rescaling, the enclosing sphere can have radius $2$ and both inputs lie inside the unit ball.

If $Q$ is also $\delta$-separated, the two lower bounds give sharp total worst-case face complexity $\Theta_d(\delta^{-(d-1)k})$. With $\delta$ a sufficiently small constant times $\sqrt\varepsilon$, the approximations have Hausdorff error at most $\varepsilon$ times the diameter of their respective input bodies.

The upper bound follows from McMullen's upper-bound theorem [McMullen (1970)](https://doi.org/10.1112/S0025579300002850). We prove the matching lower bounds by arranging that a family of $\Omega_d(\delta^{-(d-1)})$ prescribed sphere-net sites generates distinct parameters on a moment curve, and that the resulting faces survive all remaining projections.

## A polynomial construction

Write a point in $\mathbb R^d$ as $(x,z)$, where $x\in\mathbb R^{d-1}$. Choose $\tau\in(0,1/4)$ so that $d(d-1)\tau^{d-2}<1/2$, and define
$$
p_x(t)=t^d-(x_1+b)t-\sum_{j=2}^{d-1}x_jt^j
\quad (|t|\le\tau),
$$
where $b$ is a real parameter. At $x_*=(0,-1,0,\ldots,0)$ and $b=0$, the second derivative is greater than $3/2$, and $p_{x_*}'(-\tau)<0<p_{x_*}'(\tau)$. By continuity there are a bounded open box $U$ around $x_*$ and $b_0>0$ such that on $\overline U$ and $|b|\le b_0$ all these polynomials have $p_x''>1$ and the same strict endpoint derivative signs. Each has a unique minimizer $t(x,b)\in(-\tau,\tau)$.

Given any finite set of distinct $x_1,\ldots,x_m$ in $U$, one can choose a single $b\in(-b_0,b_0)$ so that the minimizers $t_i=t(x_i,b)$ are all distinct. Indeed, if $x_i$ and $x_j$ have a common critical point $t$, subtraction of the derivative equations gives
$$
\sum_{\ell=1}^{d-1}\ell(x_{i,\ell}-x_{j,\ell})t^{\ell-1}=0.
$$
This polynomial is nonzero and has finitely many roots. Each root and either derivative equation determine at most one $b$. There are finitely many pairs. Avoiding their exceptional values gives $p_{x_i}(t_j)>p_{x_i}(t_i)$ for $j\ne i$.

For a $k$-element subset $A$ of $\{1,\ldots,m\}$ put
$$
F_A(t)=
\begin{cases}
\displaystyle\prod_{i\in A}(t-t_i)^2,&d=2k,\\
\displaystyle(t+1)\prod_{i\in A}(t-t_i)^2,&d=2k+1.
\end{cases}
$$
It is monic of degree $d$, nonnegative on $[-\tau,\tau]$, and vanishes there precisely at the selected $t_i$. Write $F_A(t)=t^d+\sum_{j=0}^{d-1}c_j(A)t^j$, set $x^A_1=-c_1(A)-b$ and $x^A_j=-c_j(A)$ for $j\ge2$. Then
$$
p_{x^A}(t)=F_A(t)-F_A(0).
$$
In particular its minimum on $\{t_1,\ldots,t_m\}$ occurs exactly at the indices in $A$. All coefficients of $F_A$ are bounded in terms of $d$, since $|t_i|\le\tau$. Fix a constant $W$ large enough that $\overline U$ and every such $x^A$ lie in $(-W+1,W-1)^{d-1}$. This choice precedes the choice of net.

## Dudley's outer approximation

Choose $R$ sufficiently large, in terms of $W$ and $d$, so that the box $[-W,W]^{d-1}\times[-1,2]$ lies in $B(0,R/2)$ and points on the upper hemisphere with $x\in U$ have $z>2$. Let $Q$ be any finite $\delta$-net of $S_R$. Select the sites $q_i=(x_i,z_i)$ of $Q$ on this upper cap, with $x_i\in U$. They have distinct horizontal coordinates. To count them, take a fixed closed subbox $U_0\subset U$ of positive volume, at positive distance from $\partial U$. Every point $(x,\sqrt{R^2-\|x\|^2})$ with $x\in U_0$ is within $\delta$ of one of the selected sites for all sufficiently small $\delta$. Their horizontal $\delta$-balls therefore cover $U_0$, so their number satisfies
$$
m\ge \frac{\operatorname{vol}_{d-1}(U_0)}
{\operatorname{vol}_{d-1}(B^{d-1}_1)\delta^{d-1}}
=\Omega_d(\delta^{-(d-1)}).
$$
Apply the polynomial construction to these coordinates, choosing $b$ and the distinct $t_i$.

For a sufficiently small $\eta>0$, set
$$
K_{\mathrm{out}}=
\{(x,z): |x_j|\le W\ (1\le j<d),\
 -1\le z,\ z\le1+\eta p_x(t_i)\ (1\le i\le m)\}.
$$
Uniform boundedness of the polynomials on the box permits a choice of $\eta$ such that all the upper right-hand sides lie in $[1/2,3/2]$. Thus $K_{\mathrm{out}}$ is a compact convex polytope containing the box $[-W,W]^{d-1}\times[-1,1/2]$, with its diameter and inradius bounded independently of $\delta$. Denote its $i$th roof hyperplane by $H_i$. It has outer normal
$$
n_i=(\eta t_i,\eta t_i^2,\ldots,\eta t_i^{d-1},1)
$$
and constant $h_i=1+\eta(t_i^d-bt_i)$, so $H_i=\{y:\langle n_i,y\rangle=h_i\}$.

We claim that $H_i$ is actually the projection hyperplane selected by the site $q_i$. Its orthogonal projection onto $H_i$ is
$$
a_i(\eta)=q_i-
\frac{\langle n_i,q_i\rangle-h_i}{\|n_i\|^2}\,n_i.
$$
As $\eta\to0$, this tends to $(x_i,1)$, while the coefficient of $n_i$ tends to $z_i-1>0$. At the limiting horizontal coordinate all the gaps $p_{x_i}(t_j)-p_{x_i}(t_i)$, $j\ne i$, are strictly positive. By continuity they remain positive at the horizontal coordinate of $a_i(\eta)$ for sufficiently small $\eta$. We may arrange this simultaneously for all pairs because the net is finite. Thus $a_i(\eta)$ lies on the $i$th roof plane and strictly satisfies every other defining inequality of $K_{\mathrm{out}}$. Moreover, $q_i-a_i(\eta)$ is a positive multiple of its outer normal. For every $y\in K_{\mathrm{out}}$ we have
$\langle q_i-a_i(\eta),y-a_i(\eta)\rangle\le0$.
This characterizes the metric projection, by expanding $\|q_i-y\|^2$. Hence $a_i(\eta)=P_{K_{\mathrm{out}}}(q_i)$, proving the claim.

Write $D=D_Q(K_{\mathrm{out}})$. Every $H_i$ is a supporting hyperplane of $D$, which contains $K_{\mathrm{out}}$. For a $k$-element set $A$, define
$$
w_A=(x^A,1-\eta F_A(0)).
$$
Because $p_{x^A}(t)=F_A(t)-F_A(0)$, the point $w_A$ satisfies exactly the roof equalities indexed by $A$, and all the other roof inequalities strictly. Its box and bottom inequalities are strict for sufficiently small $\eta$. There are finitely many $A$, so one $\eta>0$ satisfies all these conditions together with the preceding ones.

The $k$ normals $n_i$, $i\in A$, are linearly independent: the columns given by the last coordinate and the first $k-1$ powers of $t_i$ form a scaled Vandermonde matrix. Thus $\bigcap_{i\in A}H_i$ is an affine space of dimension $d-k$. In that space $K_{\mathrm{out}}$ contains a relatively open neighborhood of $w_A$, since all its other constraints are strict. That neighborhood belongs to $D$ as well. Consequently
$$
G_A=D\cap\bigcap_{i\in A}H_i
$$
is an exposed face of dimension exactly $d-k$ (the sum of the $k$ supporting inequalities exposes it). Distinct sets $A$ give distinct faces, since $w_A$ lies on precisely the selected roof planes. There are at least $\binom{m}{k}=\Omega_d(\delta^{-(d-1)k})$ such faces.

It is important that every additional projection halfspace contains $K_{\mathrm{out}}$; it cannot cut away a relative neighborhood used in the count. The proof works for the prescribed net, not just for a net augmented with specially chosen sites.

## The inner projection hull

We use the same sphere and the polynomial construction in a second coordinate chart. Let $e=(0,\ldots,0,1)$ and, on the sphere above $e$, put
$$
x(q)=\frac{(q_1,\ldots,q_{d-1})}{q_d-1}.
$$
The ray from $e$ in direction $(x,1)$ meets $S_R$ at exactly one point with positive ray parameter. On the compact patch corresponding to $\overline U$ and a slightly larger box, this chart and its inverse are Lipschitz, with constants depending only on the dimension and $R$. This follows also directly from the smooth quadratic formula for the ray intersection, with $q_d-1$ bounded away from zero there. Therefore the sites $q_i$ for which $x_i=x(q_i)\in U$ have distinct coordinates whose $C_d\delta$-balls cover $U_0$, for small $\delta$. Again $m=\Omega_d(\delta^{-(d-1)})$.

Choose $b$ and distinct minimizers $t_i$ for these $x_i$. Define
$$
v_i=e+\eta w(t_i),\qquad
w(t)=(t,t^2,\ldots,t^{d-1},bt-t^d).
$$
Fix a small $a>0$ such that $|\langle x,y\rangle|\le1/2$ whenever
$x\in[-W,W]^{d-1}$ and $y\in[-a,a]^{d-1}$. Put
$$
B_0=[-a,a]^{d-1}\times\{-1\},\qquad
K_{\mathrm{in}}=\operatorname{conv}\bigl(B_0\cup\{v_1,\ldots,v_m\}\bigr).
$$
For small $\eta$ this is a full-dimensional convex polytope within $B(0,R/2)$ (increase $R$ initially if needed). It contains a fixed ball around the origin: the pyramid $\operatorname{conv}(B_0\cup\{v_1\})$ has apex close to $e$ and base fixed at height $-1$. Its slices at heights $|z|\le1/4$ contain a fixed horizontal cube about the origin. This also supplies a diameter lower bound independent of $\delta$.

Set $N_i=(x_i,1)$ and $\lambda_i=q_{i,d}-1>0$. Then $q_i-e=\lambda_i N_i$ and $\langle N_i,w(t)\rangle=-p_{x_i}(t)$. For $j\ne i$,
$$
\begin{aligned}
\langle q_i-v_i,v_j-v_i\rangle
={}&-\eta\lambda_i\bigl(p_{x_i}(t_j)-p_{x_i}(t_i)\bigr)\\
&-\eta^2\langle w(t_i),w(t_j)-w(t_i)\rangle<0
\end{aligned}
$$
when $\eta>0$ is sufficiently small, using the strictly positive gaps. For $(y,-1)\in B_0$, the limiting corresponding scalar product is
$$
\langle q_i-e,(y,-1)-e\rangle
=\lambda_i(\langle x_i,y\rangle-2)\le-\tfrac32\lambda_i.
$$
Compactness of $B_0$ and finiteness of the net give the strict inequality also for all small $\eta>0$. By convexity, $\langle q_i-v_i,y-v_i\rangle\le0$ for every $y\in K_{\mathrm{in}}$. The projection characterization now yields $P_{K_{\mathrm{in}}}(q_i)=v_i$.

Put $I=I_Q(K_{\mathrm{in}})$. It contains every selected $v_i$ and is contained in $K_{\mathrm{in}}$. For a $k$-element set $A$, the functional with normal $N_A=(x^A,1)$ has values
$$
\langle N_A,v_j\rangle
=1+\eta F_A(0)-\eta F_A(t_j).
$$
It is maximized among the $v_j$ precisely for $j\in A$. On $B_0$ it has value at most $-1/2$, strictly below this maximum. Hence it exposes the face $\operatorname{conv}\{v_i:i\in A\}$ of $K_{\mathrm{in}}$. The same face occurs in $I$, which contains its vertices and lies inside $K_{\mathrm{in}}$. The $k$ points are affinely independent by the Vandermonde matrix with columns $1,t,\ldots,t^{k-1}$. Thus these are distinct $(k-1)$-dimensional faces, giving the same lower count $\binom{m}{k}=\Omega_d(\delta^{-(d-1)k})$.

## A parallel-surface net variant

The inner example can also be constructed with a maximal separated net on the boundary of $K_{\mathrm{in}}+B^d_1$, where $B^d_1$ is the closed Euclidean unit ball. Choose $\Omega_d(\delta^{-(d-1)})$ coordinates $x_i\in U$ whose unit directions $u_i=(x_i,1)/\|(x_i,1)\|$ are $2\delta$-separated; a grid in a compact subbox of the bi-Lipschitz chart provides them. Construct $K_{\mathrm{in}}$ and $v_i$ as above. The linear functional $N_i$ is maximized uniquely at $v_i$ by the polynomial gap argument, so $v_i+u_i$ lies on the offset boundary and has projection $v_i$. These sites remain $\delta$-separated for sufficiently small $\eta$, since all $v_i$ are uniformly within $O_d(\eta)$ of $e$. Extend them to a maximal $\delta$-separated set on that compact boundary. The preceding exposed-face proof still applies.

The resulting net has $O_d(\delta^{-(d-1)})$ sites. Indeed $K_{\mathrm{in}}+B^d_1$ contains the unit ball about the origin and lies in a fixed ball of radius $M$. Its gauge $g$ satisfies $|g(u)-g(v)|\le\|u-v\|$ by subadditivity and containment of the unit ball. On the unit sphere $g\ge1/M$, so the radial function $1/g$ is $M^2$-Lipschitz. The radial boundary map is therefore Lipschitz with dimension-dependent constant. Separated points of the offset boundary correspond to separated directions on the unit sphere, giving the claimed cardinality. This is an existence example for the offset-net variant, not a bound for every adaptive net on the offset surface.

## Hausdorff error and the matching upper bound

For completeness, we show that the large face counts do not come from loss of approximation accuracy. Let any convex body $K\subset B(0,R-1)$ and any $\delta$-net $Q\subset S_R$ be given. For a point $p\in\partial K$ and an outward unit normal $u$ there, choose $q=p+tu$ on $S_R$. Then $t\ge1$ and $P_K(q)=p$. Let $q'\in Q$ satisfy $\|q-q'\|\le\delta$, put $p'=P_K(q')$ and $u'=(q'-p')/\|q'-p'\|$. The projection inequalities imply
$$
\|p-p'\|^2\le\langle p-p',q-q'\rangle,
$$
hence $\|p-p'\|\le\delta$. Both residual lengths are at least $1$, so $\|u'-u\|\le4\delta$ and $\langle u,u'\rangle\ge1/2$ for small $\delta$.

For any $y\in D_Q(K)\setminus K$ apply this construction to its metric projection $p$ and write $y=p+su$ with $s>0$. The halfspace generated by $q'$ implies
$$
\tfrac12s\le s\langle u,u'\rangle
\le\langle u',p'-p\rangle
\le\|u'-u\|\|p'-p\|\le4\delta^2,
$$
where $\langle u,p'-p\rangle\le0$. Thus $D_Q(K)$ is bounded and its Hausdorff distance from $K$ is at most $8\delta^2$.

For the inner approximation take any unit direction $u$ and a support point $p$ of $K$ in that direction. As above choose $q,q'$ and $p',u'$. Writing $h_L(u)=\max_{y\in L}\langle u,y\rangle$ for the support function of a compact convex set $L$, we have
$$
0\le h_K(u)-h_{I_Q(K)}(u)
\le\langle u,p-p'\rangle
\le\|u-u'\|\|p-p'\|\le4\delta^2.
$$
The middle inequality uses $\langle u',p-p'\rangle\le0$. By the support-function characterization of Hausdorff distance, the inner error is at most $4\delta^2$. The same proof works with a $\delta$-net on the offset surface: take $q=p+u$, and both residual lengths equal $1$.

A maximal $\delta$-separated sphere net is a $\delta$-net and has $M=\Theta_d(\delta^{-(d-1)})$ points by covering and packing. The outer output has at most $M$ facets, and the inner output at most $M$ vertices. Both are full-dimensional for the constructed inputs and small $\delta$: the outer contains its input, and the inner is within $O(\delta^2)$ of a body containing a fixed ball. McMullen's upper-bound theorem [McMullen (1970)](https://doi.org/10.1112/S0025579300002850), with polarity for the facet version, gives $O_d(M^{\lfloor d/2\rfloor})$ total faces. The lower bounds above attain this exponent. Uniformly positive input diameters allow us to choose $\delta=c_d\sqrt\varepsilon$ for a sufficiently small $c_d>0$ to achieve relative Hausdorff error $\varepsilon$. Since the original bodies lie within $B(0,R/2)$, scaling all coordinates by $2/R$ gives the radius-$2$ formulation. In dimensions $2$ and $3$ the upper-bound theorem gives linear complexity in $M$ and the Euclidean ball gives the matching order; the discrepancy from optimal existential approximation begins at $d=4$.

## Related Work

Dudley's original approximation argument [Dudley (1974), Lemmas 4.4–4.5, pp. 233–234](https://doi.org/10.1016/0021-9045(74)90120-8) uses nearest points from an enclosing sphere and their tangent hyperplanes in the analytic-boundary setting, followed by a separate discretization for the entropy estimate. The modern form, with exact projections of a maximal separated net onto a general compact convex body, is given explicitly by Har-Peled and Jones [Har-Peled–Jones (2024), Theorem 1.1](https://arxiv.org/abs/1912.01977v2). Kamenev [Kamenev (2018), Theorems 1 and 3 and the corollary](https://arxiv.org/abs/1810.12098v2) studies optimal non-adaptive approximations by projection, including the quadratic error for a prescribed sphere net. These results bound the Hausdorff error and the number of facets or vertices, not the total number of faces of the resulting polytope.

The distinction between two inner and outer vertex constructions is worth making explicit. The original Bronshtein–Ivanov paper [Bronshtein–Ivanov (1975), Lemmas 1–4 and proof of the theorem](https://www.mathnet.ru/eng/smj4199) uses a net on the exterior parallel surface and forms the hull of points $x_i+\varepsilon\nu(x_i)$, shifted outwards along unit normals. That hull contains the body. (The manuscript was received in 1974 and published in 1975.) Reisner, Schütt and Werner [Reisner–Schütt–Werner (2001), Lemma 2.4 and Propositions 2.5 and 2.7](https://case.edu/artsci/math/werner/publications/rsw.pdf#page=4) use the associated projection net for internal vertex and external facet approximations. Naszódi, Nazarov and Ryabogin [Naszódi–Nazarov–Ryabogin (2020), §6](https://www.math.kent.edu/ ryabogin/NNR3.pdf#page=5) likewise discuss nets on parallel boundaries. The construction analysed here is the unshifted inner hull explicitly described by Arya, da Fonseca and Mount [Arya–da Fonseca–Mount, SoCG presentation (2016), pp. 5–6](https://pageperso.lis-lab.fr/guilherme.fonseca/polytopecomp_socg_slides.pdf#page=5), [Arya–da Fonseca–Mount (2018), §4 and Fig. 4](https://arxiv.org/pdf/1807.00484v1#page=10); we do not assert the same lower bound for the shifted hull in the 1975 proof.

Related exact nearest-neighbor sampling from a sphere for a finite input point set is used by Yu et al. [Yu et al. (2008), §2, Theorem 2.2](https://users.cs.duke.edu/ pankaj/publications/papers/core-prac.pdf#page=4). In our inner example the selected $v_i$ are unique nearest points of the whole convex hull and therefore also unique nearest neighbors in its finite defining set. Cornelissen, Apers and Gribling [Cornelissen–Apers–Gribling (2025), §3.1, Algorithm 1 and Theorem 11](https://doi.org/10.4230/LIPIcs.ICALP.2025.61) instead use approximate projections and analyse the query complexity of computing an $\varepsilon$-kernel. Our argument concerns the total face count of the exact-projection output and does not give a lower bound for such query complexity or for all choices of approximate projection.

The general upper exponent in this note is already a consequence of McMullen's theorem [McMullen (1970)](https://doi.org/10.1112/S0025579300002850), as noted in the introduction of the original paper [Arya–da Fonseca–Mount (2017)](https://cse.hkust.edu.hk/faculty/arya/pub/dcg17.pdf#page=21) and its sequel [R. Arya et al. (2022)](https://arxiv.org/abs/1910.14459v3). Those papers and Abdelkader Abdelrazek's dissertation [Abdelkader Abdelrazek (2020), §2.1.2](https://doi.org/10.13016/ml6t-2nzv) discuss the gap between this generic estimate and optimal existential approximation. A generic cyclic polytope alone does not establish such complexity for an actual projection-net output. Our construction uses the classical square-product exposing polynomials, with the additional step of activating $\Omega_d(\delta^{-(d-1)})$ distinct moment-curve parameters through exact projections of prescribed sphere sites and preserving the resulting faces in the output.

The variable-layer Macbeath construction in [R. Arya et al. (2022), Theorem 1.1](https://arxiv.org/abs/1910.14459v3) attains optimal existential all-face complexity. Subsequent area-sensitive [Arya–da Fonseca–Mount (2026), Theorem 1](https://arxiv.org/abs/2306.15648v2) and volume-sensitive [Arya–Mount (2025), Theorem 1](https://doi.org/10.1007/s00454-025-00780-z) results improve existential bounds on facets, while the economical convex coverings of [Arya–da Fonseca–Mount (2024)](https://doi.org/10.1137/23M1568351) are adapted to the shape of the body. These are different approximation constructions. They leave intact the uniform fixed-net lower bound proved above.

## AI Usage
OpenAI Dot led the research, including the construction, proof, literature search and preparation of this note.

## AI Reviewers
 A separate OpenAI Dot reviewer checked both mathematical proofs, the original question and the related literature. A further independent source and priority check verified the precise historical and modern algorithm formulations. This is not human peer review or a claim of formal verification.

## References

- Arya–da Fonseca–Mount (2016). [On the combinatorial complexity of approximating polytopes](https://arxiv.org/abs/1604.01175v1). Preprint.
- Arya–da Fonseca–Mount (2017). [On the combinatorial complexity of approximating polytopes](https://doi.org/10.1007/s00454-016-9856-5). Discrete & Computational Geometry, 58, 849–870.
- Arya–da Fonseca–Mount, SoCG presentation (2016). [The combinatorial complexity of approximating polytopes](https://pageperso.lis-lab.fr/guilherme.fonseca/polytopecomp_socg_slides.pdf). 32nd International Symposium on Computational Geometry (SoCG), presentation slides.
- Arya–da Fonseca–Mount (2018). [Approximate convex intersection detection with applications to width and Minkowski sums](https://doi.org/10.4230/LIPIcs.ESA.2018.3). 26th Annual European Symposium on Algorithms (ESA 2018), 112, 3:1–3:14.
- R. Arya et al. (2022). [Optimal bound on the combinatorial complexity of approximating polytopes](https://doi.org/10.1145/3559106). ACM Transactions on Algorithms, 18, 35:1–35:29.
- Dudley (1974). [Metric entropy of some classes of sets with differentiable boundaries](https://doi.org/10.1016/0021-9045(74)90120-8). Journal of Approximation Theory, 10, 227–236.
- Bronshtein–Ivanov (1975). [The approximation of convex sets by polyhedra](https://doi.org/10.1007/BF00967115). Siberian Mathematical Journal, 16, 852–853.
- McMullen (1970). [The maximum numbers of faces of a convex polytope](https://doi.org/10.1112/S0025579300002850). Mathematika, 17, 179–184.
- Har-Peled–Jones (2024). [A proof of Dudley's convex approximation](https://sarielhp.org/p/17/dudley_approx/dudley_approx.pdf). Preprint.
- Kamenev (2018). [Optimal non-adaptive approximation of convex bodies by polytopes](https://arxiv.org/abs/1810.12098v2). Preprint.
- Reisner–Schütt–Werner (2001). [Dropping a vertex or a facet from a convex polytope](https://doi.org/10.1515/form.2001.012). Forum Mathematicum, 13, 359–378.
- Naszódi–Nazarov–Ryabogin (2020). [Fine approximation of convex bodies by polytopes](https://arxiv.org/abs/1705.01867v1). American Journal of Mathematics, 142, 809–820.
- Yu et al. (2008). [Practical methods for shape fitting and kinetic data structures using coresets](https://doi.org/10.1007/s00453-007-9067-9). Algorithmica, 52, 378–402.
- Cornelissen–Apers–Gribling (2025). [How to compute the volume in low dimension?](https://doi.org/10.4230/LIPIcs.ICALP.2025.61). 52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025), 334, 61:1–61:18.
- Arya–da Fonseca–Mount (2026). [Optimal area-sensitive bounds for polytope approximation](https://doi.org/10.1007/s00454-025-00815-5). Discrete & Computational Geometry, 75, 709–746.
- Arya–Mount (2025). [Optimal volume-sensitive bounds for polytope approximation](https://doi.org/10.1007/s00454-025-00780-z). Discrete & Computational Geometry, 74, 839–871.
- Arya–da Fonseca–Mount (2024). [Economical convex coverings and applications](https://doi.org/10.1137/23M1568351). SIAM Journal on Computing, 53, 1002–1038.
- Abdelkader Abdelrazek (2020). [Adaptive sampling for geometric approximation](https://doi.org/10.13016/ml6t-2nzv). University of Maryland, College Park.
