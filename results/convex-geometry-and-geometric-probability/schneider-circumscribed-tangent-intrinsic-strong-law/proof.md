# Intrinsic-volume strong laws for random circumscribed tangent polytopes (2004/2017)

[Original source](https://home.mathematik.uni-freiburg.de/rschnei/Handbook.Schneider.pdf#page=14) · [PDF](note.pdf).

## Statement

The question is posed in Schneider’s 2004 handbook chapter (Schneider
2004), §12.3.1, p. 14 of the author PDF, and reiterated in the 2017
edition (Schneider 2017), p. 16. Given a convex body $K$ with $C^2$
boundary and positive curvature, take independent identically
distributed points $X_i$ on $\partial K$ with positive continuous
density $h$ relative to surface area. Let $P_n$ be the intersection of
their supporting closed halfspaces containing $K$ and a fixed large cube
$Q$ containing $K$ strictly in its interior. Schneider asks whether
$$n^{2/(d-1)}\big(V_j(P_n)-V_j(K)\big)$$ converges almost surely to a
positive constant for each $j=1,\ldots,d$. The planar result and the
volume case were already known (Schneider 1988; Reitzner 2002).

> “converges almost surely to a positive constant, if $n\to\infty$”
> (Schneider, 2004, Section 12.3.1, p. 14 of author PDF).

Write $\kappa_i$ for unit-ball volume in dimension $i$, with
$\kappa_0=1$, and let $\kappa(y)$ be the Gauss curvature at
$y\in\partial K$. Write $H_\ell(y)$ for the normalized elementary
symmetric mean of order $\ell$ of the $d-1$ principal curvatures, and
$H_0=1$.

<div class="theorem">

**Theorem 1**. *For every $d\geq2$, under the hypotheses just stated,
simultaneously for $1\leq j\leq d$,
$$n^{2/(d-1)}\big(V_j(P_n)-V_j(K)\big)\longrightarrow C_j(K,h)
\quad\text{almost surely and in }L^1,$$ where $0<C_j(K,h)<\infty$. With
$m=d-1$, $k=d-j$, the exact constant is $$\begin{aligned}
C_j(K,h)&=\frac{\binom{d-1}{j-1}}{\kappa_{d-j}}\,c_{m,k}
 \int_{\partial K}H_{d-j}(y)
 \left(\frac{\sqrt{\kappa(y)}}{h(y)}\right)^{2/m}dS(y),\\
c_{m,k}&=\frac{\Gamma(k+1+2/m)}{2\kappa_m^{2/m}\Gamma(k+1)}
 \left(1-\frac{2k}{(k+1)(m+2)}\right).
\end{aligned}$$*

</div>

## Uniform geometric estimates

Translate $K$ so that $0\in\operatorname{int}K$ and choose $r,R>0$ with
$rB\subset K\subset RB$. For a boundary point $x$, let $u_x$ be its
outer unit normal; for a unit vector $v$, let $y(v)$ be the unique
support point. Compact $C^2$ positive curvature gives uniform constants
$c,C>0$ such that $$\begin{aligned}
u_x\cdot(x-q)&\geq c|x-q|^2 &&(q\in K,\ x\in\partial K),\label{gap}\\
u_x\cdot(x-y)&\leq C|x-y|^2,\quad |u_x-u_y|\leq C|x-y|
 &&(x,y\in\partial K).\label{up}
\end{aligned}$$ Indeed, use the uniformly positive quadratic inward gap
in each local tangent chart, with the inward normal displacement also
controlling its own square on a compact neighborhood. For separated
pairs use compactness, strict supporting gap and finite diameter. The
Gauss map and its inverse are Lipschitz, by local derivative bounds and
compactness.

If the samples are a $b$-net on $\partial K$, any $p\in P_n\setminus K$
has nearest point $q\in\partial K$ with $p=q+t u_q$. Choose a sample $x$
with $|x-q|\leq b$; its tangent inequality and
<a href="#up" data-reference-type="eqref" data-reference="up">[up]</a>
imply $t\,u_x\cdot u_q\leq Cb^2$, hence $t\leq C'b^2$. Therefore, for
sufficiently small $b$,
$$K\subset P_n\subset K+Cb^2B\subset(1+Cb^2/r)K.\label{mesh}$$ Here and
below constants may change. The mass of any sufficiently small surface
ball of radius $b$ is at least $cb^m$ and the boundary has a $b/2$-net
of size at most $Cb^{-m}$. Hence the event $G_n$ that the samples form a
$b_n$-net, with $$b_n=(A\log n/n)^{1/m},$$ has failure probability
$O(n^{-D})$ for any prescribed $D$, by taking $A$ sufficiently large.
This follows by the union bound. The cube bounds all intrinsic volumes
and projected radii even off $G_n$.

## A local Poisson maximum

Fix a $j$-plane $E$ and $w\in S(E)$. Write
$z=\rho_E(w)w\in\partial(K|E)$, where $\rho_E$ is the radial function.
Its unique outer unit normal $v\in S(E)$ is well-defined: the projection
has unique support points, and if two directions supported at the same
projected point, either lifted point would be supported by both in $K$,
contradicting smoothness. Thus $z$ is the projection of $y=y(v)$. We
have $v\cdot w\geq r/R$.

Use tangent coordinates $(s,t)$ at $y$, with $s\in v^\perp$, in which
the boundary is $t=f(s)$ with $f(0)=0$, $Df(0)=0$ and $D^2f(0)=-A_y$, a
positive definite curvature matrix. Put $a=n^{-1/m}$. The tangent plane
at $s_i=a\xi_i$ imposes, for $s=aq$, $t=a^2H$,
$$H\leq \tfrac12\xi_i^{\mathsf T}A_y\xi_i-(A_y\xi_i)\cdot q+o(1).\label{taylor}$$
The remainder is uniform on bounded scaled coordinate sets by $C^2$
Taylor expansion. The sample process in scaled coordinates converges
locally to a Poisson point process of intensity $h(y)$: counts in
disjoint bounded sets with null boundary have asymptotically independent
Poisson distributions by the multinomial limit, and conditional
locations converge in distribution to uniform locations.

Decompose $v^\perp=L\oplus M$ with $L=E\cap v^\perp$, $M=E^\perp$. The
projected outer endpoint on the ray is obtained by maximizing $t\geq0$
subject to all tangent constraints and
$$s_L=t\,\frac{w-(v\cdot w)v}{v\cdot w}.\label{ray}$$ The radius
increment equals $t/(v\cdot w)$. In scaled coordinates
<a href="#ray" data-reference-type="eqref"
data-reference="ray">[ray]</a> forces $q_L=O(aH)$.

We give localization and uniform integrability details. For $R_1\geq1$
with $aR_1$ sufficiently small, place $2m$ disjoint tangent balls of
radius $\delta aR_1$ centered at $\pm a R_1e_\ell$ in an orthonormal
tangent basis, where $\delta>0$ is fixed small. With probability at
least $1-2m\exp(-cR_1^m)$ every ball contains a sample, uniformly in
$y$. For any $s$, one selected sample satisfies
$-Df(s_i)\cdot s\geq caR_1|s|$ by uniform positive definiteness of $A_y$
and the first derivative Taylor formula. Also
$f(s_i)-Df(s_i)\cdot s_i\leq Ca^2R_1^2$. Thus every feasible point with
$t\geq0$ satisfies $$t+caR_1|s|\leq Ca^2R_1^2,\qquad
 |s|\leq CaR_1,\quad t\leq Ca^2R_1^2.\label{stencil}$$ On this event,
constraints from all samples outside a sufficiently enlarged tangent
ball of radius $C'aR_1$ are automatic. Indeed, their supporting gap at
$y$ is at least $c|x-y|^2$ by <a href="#gap" data-reference-type="eqref"
data-reference="gap">[gap]</a>, whereas their normal displacement at
$y+s+tv$ is at most $C|x-y|aR_1+Ca^2R_1^2$ by
<a href="#up" data-reference-type="eqref" data-reference="up">[up]</a>.
The first dominates for $|x-y|\geq C''aR_1$. The cube is inactive near
$y$. Exactly the same stencil argument localizes the limiting Poisson
program.

Write $$H_n=a^{-2}(v\cdot w)(\rho_{P_n|E}(w)-\rho_E(w)).$$ The stencil
gives $\Pr(H_n>CR_1^2)\leq C\exp(-cR_1^m)$ up to $R_1=r_*/a$ for a fixed
sufficiently small $r_*>0$. For larger thresholds, use the stencil at
that cutoff, the exceptional probability $O(e^{-cn})$ and the
deterministic cube bound $H_n=O(a^{-2})$. Adjusting constants gives
$$\Pr(H_n>s)\leq C e^{-cs^{m/2}}\quad(s\geq1),$$ uniformly in $E,w,n$.
In particular the $H_n$ are uniformly integrable.

Let $\Pi_h$ be the limiting process in $\mathbb R^m$. On fixed
successful stencils, the finite-window programs converge by
<a href="#taylor" data-reference-type="eqref"
data-reference="taylor">[taylor]</a>–<a href="#ray" data-reference-type="eqref"
data-reference="ray">[ray]</a>: $$H_n\ \xrightarrow{\mathrm{law}}\
 \max_{q\in M}\min_{\xi\in\Pi_h}
 \big(\tfrac12\xi^{\mathsf T}A_y\xi-(A_y\xi)\cdot q\big).\label{limitLP}$$
For precision, couple the finite configurations on the enlarged window
so that counts and positions converge. Ball boundaries have zero
probability, so the stencil persists. Compactness of the localized
maximizers gives the upper limit inequality. At any limiting optimizer
$(q,H)$, replace it by $(1-\epsilon)(q,H)$: because the finite
intercepts at $(0,0)$ are strictly positive, every inequality becomes
strict. Choose its finite-sample $L$-component as required by
<a href="#ray" data-reference-type="eqref"
data-reference="ray">[ray]</a>; it tends to zero and preserves
feasibility eventually. This gives the lower limit, then let
$\epsilon\downarrow0$. Off the stencil the probability is uniformly
$O(e^{-cR_1^m})$, so sending $R_1\to\infty$ proves
<a href="#limitLP" data-reference-type="eqref"
data-reference="limitLP">[limitLP]</a>. Positivity of the limit follows
at $q=0$ from the positive nearest-site distance; existence and
finiteness follow from the stencils.

Change variables by $A_y^{1/2}$, so the process becomes isotropic with
intensity $h(y)/\sqrt{\kappa(y)}$, and $M$ becomes a $k$-plane, $k=d-j$.
Scaling the intensity to one and using uniform integrability yields
$$\lim_n\mathbb E H_n=c_{m,k}
\left(\frac{\sqrt{\kappa(y)}}{h(y)}\right)^{2/m},\qquad
c_{m,k}=\mathbb E\max_{q\in M_0}\min_{\xi\in\Pi}
 (|\xi|^2/2-\xi\cdot q),\label{meanLP}$$ for a fixed $k$-plane $M_0$ and
a unit-intensity homogeneous Poisson process $\Pi$ in $\mathbb R^m$.

## The expectation constant

Let $dE$ be normalized Haar probability on the Grassmannian and
$d\sigma_E$ ordinary sphere area (counting measure for $j=1$). The
radial volume formula, Kubota’s formula, and
<a href="#meanLP" data-reference-type="eqref"
data-reference="meanLP">[meanLP]</a> with the uniform moment bound give
$$\lim_n n^{2/m}\mathbb E(V_j(P_n)-V_j(K))=
a_{d,j}c_{m,k}\int_{G(d,j)}\int_{S(E)}
\frac{\rho_E(w)^{j-1}}{v\cdot w}
\left(\frac{\sqrt{\kappa(y(v))}}{h(y(v))}\right)^{2/m}d\sigma_E(w)dE,\label{flag}$$
where $a_{d,j}=\binom dj\kappa_d/(\kappa_j\kappa_{d-j})$. The
radial-power difference divided by $j$ is the radial difference times a
bounded factor tending in probability to $\rho_E^{j-1}$, so the same
uniform integrability justifies this limit under the integrals.

The radial factor $\rho_E^{j-1}/(v\cdot w)$ converts to surface measure
on $\partial(K|E)$. For a support function $g=h_L$, differentiation of
Kubota’s formula at $K+tL$ gives
$$a_{d,j}\int_{G(d,j)}\int_{\partial(K|E)}g(v)dS_E\,dE
=\frac{\binom{d-1}{j-1}}{\kappa_{d-j}}
\int g(v)\,dS(K[j-1],B[d-j],v).$$ Here the right-hand measure is the
mixed area measure with $d-1$ entries. Its density relative to spherical
area is the normalized symmetric mean of order $j-1$ of the principal
radii. Multiplication by Gauss curvature converts this density to
$H_{d-j}(y)dS(y)$ under the inverse Gauss map. Every continuous $g$ is a
uniform limit of differences of support functions, by smoothing and
adding a sufficiently large constant to smooth functions. Hence the
identity extends to the continuous weight in
<a href="#flag" data-reference-type="eqref"
data-reference="flag">[flag]</a>. This proves formula (1) with the
Poisson constant in <a href="#meanLP" data-reference-type="eqref"
data-reference="meanLP">[meanLP]</a>, and strict positivity and
finiteness.

## Evaluation of the Poisson constant

For $k=0$ the maximum is half the squared distance to the nearest
Poisson site. The radius has tail $\exp(-\kappa_m R^m)$, giving
$c_{m,0}=\Gamma(1+2/m)/(2\kappa_m^{2/m})$.

For $k\geq1$, the optimal $q\in M_0$ almost surely has exactly $k+1$
active sites $\xi_0,\ldots,\xi_k$. Indeed, a stencil localizes the
optimizer and the active set. Concave optimality requires zero in the
convex hull of the projected active sites. In every bounded window the
Poisson tuple is absolutely continuous: almost surely, any $k+1$
projected sites are affinely independent, no subset of at most $k$ has
affine hull containing zero, and no $k+2$ lie on a common sphere
centered in $M_0$ (the first $k+1$ fix the center and radius). Countable
exhaustion gives these properties simultaneously. Thus zero is interior
to the projected active simplex and the optimum is unique: any second
optimum would satisfy all active inequalities, whose strictly positive
barycentric combination forces equality in each, hence the same $q$.

Parametrize the active tuple by $\xi_i=q+Ru_i$, $q\in M_0$, $R>0$,
$u_i\in S^{m-1}$, and write $z_i=P_{M_0}u_i$, $D=\det[(z_i,1)]_{i=0}^k$.
This change of coordinates is bijective off the null degeneracies
(subtract squared-distance equations to solve for $q$). Its Jacobian is
$$d\xi_0\cdots d\xi_k
=R^{(m-1)(k+1)}|D|\,dq\,dR\prod_i d\sigma(u_i):$$ the sphere tangent
blocks contribute $R^{m-1}$ each, and remaining normal components of the
$q,R$ derivatives are the rows $(z_i,1)$.

The tuple is optimizing precisely when the open ball $B(q,R)$ is empty
of other sites and $x=-q/R$ belongs to the simplex
$C_u=\operatorname{conv}(z_0,\ldots,z_k)$. Indeed a barycentric
combination with mean projected site zero bounds the value everywhere by
its value at $q$. The maximum is then $(R^2/2)(1-|x|^2)$. The Poisson
factorial moment (Mecke) formula integrates over the unique unordered
active tuple with weight $\exp(-\kappa_m R^m)/(k+1)!$. Since $dq=R^kdx$
and $|D|=k!|C_u|$, the ratio of the first moment to the normalization
yields $$c_{m,k}=\frac{\Gamma(k+1+2/m)}{2\kappa_m^{2/m}\Gamma(k+1)}
\left(1-\frac{\mathbb E(W M_2)}{\mathbb E W}\right),
\quad W=D^2,\quad M_2=\frac{1}{|C_u|}\int_{C_u}|x|^2dx,$$ where the
$u_i$ are independent uniform sphere points. Indeed the radial integrals
have powers $R^{m(k+1)-1}$ and $R^{m(k+1)+1}$.

The simplex barycentric second moment is
$$M_2=\frac{\sum_i|z_i|^2+|\sum_i z_i|^2}{(k+1)(k+2)}.$$ Let
$B_0=\operatorname{diag}(m^{-1}I_k,1)$ be the second-moment matrix of
$r_i=(z_i,1)$. By whitening and determinant expansion,
$$\mathbb EW=(k+1)!\det B_0,\quad
\mathbb E(W\mid r_1,\ldots,r_\ell)
=(k+1-\ell)!\det B_0\,
\det[(r_i^{\mathsf T} B_0^{-1}r_j)_{i,j=1}^\ell].$$ To see the
conditional identity, rotate the whitened fixed-row span to the first
$\ell$ axes and expand along those rows. The remaining random square
determinant has expected square $(k+1-\ell)!$ by independence and
identity second-moment matrices.

For one fixed row the weighting factor is $m|z|^2+1$. The sphere moments
$\mathbb E|z|^2=k/m$, $\mathbb E|z|^4=k(k+2)/(m(m+2))$ imply
$$A_1=\frac{\mathbb E(W|z_0|^2)}{\mathbb EW}
=\frac{k(k+2)/(m+2)+k/m}{k+1}.$$ For two fixed rows the factor is
$$(m|z|^2+1)(m|z'|^2+1)-(mz\cdot z'+1)^2.$$ Multiplying by $z\cdot z'$
and averaging, only the even term $-2m\,\mathbb E(z\cdot z')^2=-2k/m$
survives. Hence $$B_1=\frac{\mathbb E(Wz_0\cdot z_1)}{\mathbb EW}
=-\frac{2}{m(k+1)},\qquad
\frac{\mathbb E(W M_2)}{\mathbb E W}=\frac{2A_1+kB_1}{k+2}
=\frac{2k}{(k+1)(m+2)}.$$ This proves formula (2). For $m=k=1$ sphere
integration is counting measure and the same calculation applies.

## Concentration and the strong law

Put $F_n=V_j(P_n)-V_j(K)$. Consider two $b_n$-net configurations
differing in $\ell$ coordinates, giving $P,P'$. If one projected radial
endpoint is strictly larger for $P$, choose $p\in P$ attaining that
endpoint. Then $p$ violates a changed tangent inequality of $P'$, at
some sample $x'$. Its nearest point $q\in K$ satisfies
$|p-q|\leq Cb_n^2$ by <a href="#mesh" data-reference-type="eqref"
data-reference="mesh">[mesh]</a>; the violation and
<a href="#gap" data-reference-type="eqref"
data-reference="gap">[gap]</a> imply $|q-x'|\leq Cb_n$. For baseline
projection normal $v$, supporting point $y(v)$, we have $$v\cdot(y(v)-q)
=(\rho_E(w)-\rho_{P|E}(w))v\cdot w+v\cdot(p-q)\leq Cb_n^2,$$ so
<a href="#gap" data-reference-type="eqref"
data-reference="gap">[gap]</a> implies $|q-y(v)|\leq Cb_n$. Therefore
$v$ lies in a spherical cap of radius $Cb_n$ around $u_{x'}$. The
reverse comparison is identical with the configurations interchanged.
All changed projected radial differences are thus confined to flags
whose normals lie in at most $2\ell$ such caps, and their magnitudes are
$O(b_n^2)$.

For each $E$ the bijective map $v\mapsto w=(P_E y(v))/|P_E y(v)|$ on
$S(E)$ is uniformly Lipschitz, since $y(v)$ is Lipschitz and the
denominator is at least $r$. The spherical measure of $w$ corresponding
to a set of normals is therefore bounded by a fixed multiple of its
spherical measure in $E$. By rotational invariance, the average over $E$
of the sphere measure of a cap intersected with $S(E)$ is proportional
to the ambient spherical cap area, hence $O(b_n^m)$. Kubota and the
radial volume formula now give
$$|F_n(\mathbf x)-F_n(\mathbf x')|\leq C\ell b_n^{m+2} \label{influence}$$
for any two good configurations, including those whose intermediate
hybrids need not be good.

Apply the bounded differences inequality via a measurable extension. On
the compact good set $G_n$, $F_n$ is Lipschitz for Hamming distance with
constant $L_n=Cb_n^{m+2}$. The function $F_n$ is continuous in the
samples: the bounded cube gives upper semicontinuity of the
intersection, and scaling any feasible point slightly toward the
interior origin makes all constraints strict, giving Hausdorff lower
semicontinuity. Since $0\leq F_n\leq C_0$, extend by clipping the
McShane formula $$\widetilde F_n(\mathbf x)=
\min\{C_0,\max\{0,\inf_{\mathbf z\in G_n}
(F_n(\mathbf z)+L_n\,d_{\rm Ham}(\mathbf x,\mathbf z))\}\}.$$ It is
$L_n$-Lipschitz and agrees with $F_n$ on $G_n$. Hamming distance is
lower semicontinuous, so the infimum over compact $G_n$ is lower
semicontinuous and measurable. Independence and McDiarmid’s inequality
give
$$\Pr\left(|\widetilde F_n-\mathbb E\widetilde F_n|>\epsilon n^{-2/m}\right)
\leq 2\exp\left(-\frac{2\epsilon^2 n^{-4/m}}{nL_n^2}\right)
\leq2\exp(-c\epsilon^2 n/(\log n)^{2+4/m}).$$ This is summable. Choose
the mesh failure exponent $D>\max(2,2/m)$. Then $F_n=\widetilde F_n$
eventually almost surely and their expectations differ by $o(n^{-2/m})$.
Borel–Cantelli gives $n^{2/m}(F_n-\mathbb EF_n)\to0$ almost surely. The
same holds in $L^1$ from the variance bound
$\operatorname{Var}(\widetilde F_n)\leq nL_n^2/2$, and the negligible
bad-set error. Combining with the expectation limit completes the proof
simultaneously for all finitely many $j$.

## Related Work and scope

Schneider’s planar result (Schneider 1988) and Reitzner’s volume strong
law (Reitzner 2002) precede this work. Böröczky–Reitzner (Böröczky and
Reitzner 2004) established expectation asymptotics for volume, surface
area and mean width. Our leading coefficient is obtained independently
for every intrinsic volume; we make no claim of novelty for those
already treated expectation cases or for higher-order expansions. The
inscribed model of Turchi–Wespi (Turchi and Wespi 2018), and the
offset-hyperplane model of Bakó-Szabó–Fodor (Bakó-Szabó and Fodor 2024),
do not supply these tangent-sampling strong laws. The 2026
approximation-rigidity work (Hoehner 2026) treats circumscribed volume
and mean width in expectation. The fixed cube plays no role in the
limiting constant. No sharp statement without positive curvature is
asserted. Targeted searches including work from 2025 onward, and the
official Left to Solve solved catalogue, found no exact prior for the
all-$j$ tangent-sampling assertion; no absolute priority is claimed.

#### AI Usage.

OpenAI Dot generated the mathematical proof, literature checks,
coefficient computation and manuscript draft autonomously.

#### AI Reviewers.

A separate coordinating OpenAI Dot independently checked the original
source, uniform geometric localization, Poisson convergence, Mecke
Jacobian and simplex moments, boundary integral, and concentration proof
on 25 December 2026. No formal proof-assistant verification or
independent human review is claimed.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-bs24" class="csl-entry">

Bakó-Szabó, Alexandra, and Ferenc Fodor. 2024. “<span class="nocase">On
the variance of the mean width of random polytopes circumscribed around
a convex body</span>.” *Mathematika*.
<https://doi.org/10.1112/mtk.12266>.

</div>

<div id="ref-br04" class="csl-entry">

Böröczky, Károly, Jr., and Matthias Reitzner. 2004.
“<span class="nocase">Approximation of smooth convex bodies by random
circumscribed polytopes</span>.” *Annals of Applied Probability* 14.
<https://users.renyi.hu/~carlos/randomapprox.pdf>.

</div>

<div id="ref-hoehner" class="csl-entry">

Hoehner, Steven. 2026. “<span class="nocase">Simultaneous random
polytope approximation characterizes the Euclidean ball</span>.”
<https://arxiv.org/abs/2602.18547>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026.
“<span class="nocase">SLOP: AI-Led Research on Small and Large Open
Problems in Mathematics at Scale</span>.”
<https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-rei02" class="csl-entry">

Reitzner, Matthias. 2002. “<span class="nocase">Random polytopes are
nearly best approximating</span>.” *Rendiconti Del Circolo Matematico Di
Palermo, Serie II, Supplemento* 70: 263–78.

</div>

<div id="ref-sch88" class="csl-entry">

Schneider, Rolf. 1988. “<span class="nocase">Random approximation of
convex sets</span>.” *Journal of Microscopy* 151: 211–27.

</div>

<div id="ref-sch04" class="csl-entry">

———. 2004. “<span class="nocase">Discrete aspects of stochastic
geometry</span>.” In *<span class="nocase">Handbook of Discrete and
Computational Geometry</span>*, 2nd ed. CRC Press.
<https://home.mathematik.uni-freiburg.de/rschnei/Handbook.Schneider.pdf#page=14>.

</div>

<div id="ref-sch17" class="csl-entry">

———. 2017. “<span class="nocase">Discrete aspects of stochastic
geometry</span>.” In *<span class="nocase">Handbook of Discrete and
Computational Geometry</span>*, 3rd ed. CRC Press.
<https://home.mathematik.uni-freiburg.de/rschnei/DCG.Chapter13.pdf#page=16>.

</div>

<div id="ref-tw18" class="csl-entry">

Turchi, Nicola, and Florian Wespi. 2018. “<span class="nocase">Limit
theorems for random polytopes with vertices on convex surfaces</span>.”
*Advances in Applied Probability*.
<https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/limit-theorems-for-random-polytopes-with-vertices-on-convex-surfaces/87EC9C49CB7C891B5D6A14DDE18B22B0>.

</div>

</div>
