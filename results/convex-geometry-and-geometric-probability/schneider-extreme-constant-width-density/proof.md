# Density of extreme constant-width bodies in every dimension (1993)

Note 1168. First published 24 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that relatively indecomposable bodies of constant width are Hausdorff dense among constant-width bodies in every positive Euclidean dimension, answering the density question of Schneider (1993). Finite diameter-one chains can approximate the support points of smoothly rounded bodies. The extremal-face argument for their completions then yields the required approximants. This extends the known planar and three-dimensional density results.

Schneider [4, Section 3.2, Note 11, p. 157] asked whether relatively indecomposable bodies of constant width are dense among all bodies of constant width in higher dimensions. This is separate from his question about a possible curvature characterization. Planar density follows from Kallay's work discussed there; Hynd [3, Theorem A and its introductory consequence], published online in 2025, gives the three-dimensional case using the density of Meissner polyhedra [2], a result that Hynd attributes in substance to Sallee.

Let $E$ be a positive-dimensional finite-dimensional real Euclidean space and $U$ its unit sphere. A convex body $K$ is a nonempty compact convex set with nonempty interior. It has width $w>0$ if its support function $h_K(u)=\max_{x\in K}\langle u,x\rangle$ satisfies $h_K(u)+h_K(-u)=w$ for every $u\in U$. We normalize to width one. A width-one body is extreme modulo translations among width-one bodies if any proper Minkowski convex combination that represents it has both summands translates of it. This is equivalent to relative indecomposability in the class of constant-width bodies: in a Minkowski sum, positive widths add, so dividing each summand by its width converts the sum to a mixture of width-one bodies; a width-zero compact convex summand is a singleton. The same argument applies to weighted sums. Homothety of width-one bodies reduces to translation, and scaling recovers every prescribed positive width.

**Theorem 1.** For every width-one body $K$ in $E$ and every $\varepsilon>0$, there exists a width-one body $W$ with Hausdorff distance $d_H(K,W)<\varepsilon$ such that whenever

$$
  W=aA+(1-a)B,\qquad 0<a<1,
$$

with $A,B$ width-one bodies, both $A$ and $B$ are translates of $W$.

**Proof.** We approximate the support points by a chain of unit edges with all mutual distances at most one. Under a Minkowski decomposition, strict convexity preserves the relative positions of its vertices, as in Hynd [3, Section 2, (2.2)–(2.4)]. Thus it suffices to find such chains and obtain extreme completions.

*Selectors and the completion face.*
A width-one body has diameter one: every projection difference is at most one, and evaluating in the direction of a difference bounds its norm. Its support points at opposite normals $u,-u$ differ by exactly $u$, since their projection difference is one and their distance at most one. This also proves uniqueness of the support point at each normal. Write $f:U\to E$ for the resulting selector. It satisfies

$$
f(u)-f(-u)=u,\qquad \|f(u)-f(v)\|\le1\quad(u,v\in U).
\tag{1}
$$

Conversely any such map determines a body

$$
  B_f=\{z:\langle u,z\rangle\le\langle u,f(u)\rangle
             \text{ for every }u\in U\}.
$$

Each $f(v)$ belongs to this intersection, since $\|f(v)-f(-u)\|\le1$ and $f(u)-f(-u)=u$. For $x,y$ in the intersection the inequalities at $u$ and $-u$ give $\langle u,x-y\rangle\le1$. Taking $u=(x-y)/\|x-y\|$ for $x\ne y$ gives diameter at most one. The prescribed antipodal points give width exactly one, and $B_f$ is a nonempty closed convex subset of the unit ball about any $f(e)$, hence compact. Its difference vectors include every unit vector, so it has full affine span and therefore nonempty interior by finite-dimensional convexity. The support-halfspace description of a compact convex set shows that this construction is reciprocal to taking its selector. Minkowski convex combinations correspond to pointwise convex combinations of selectors, by the support inequalities and uniqueness. Translation adds the same vector to every selector value.

Let $p_0,\ldots,p_N$ be a finite chain, $N\ge1$, with every adjacent distance one and every mutual distance at most one. Put $e=p_0-p_1$. The classical Euclidean diameter completion theorem gives a width-one body containing the chain (Pál–Lebesgue completion and the Meissner–Jessen characterization of complete sets; see [1, Sections 1, 3 and 4.9]). Every such body has $f(e)=p_0$.

Consider the family of selectors anchored at $f(e)=p_0$, in the locally convex product space $E^U$ with its product topology. Conditions (1) and the anchor are closed convex constraints; all values lie in the compact ball about $p_0$ of radius one. Thus the family is compact by product compactness. Requiring $p_i\in B_f$ adds closed affine halfspace constraints in the selector coordinates. The completion family is consequently nonempty, compact and convex.

It is a face. Suppose $B_f=aB_g+(1-a)B_h$ contains the chain, with $g,h$ anchored and $0<a<1$. Write $p_i=ax_i+(1-a)y_i$ with $x_i\in B_g$, $y_i\in B_h$. For each adjacent edge, equality in strict convexity of the unit ball gives

$$
  x_i-x_{i+1}=y_i-y_{i+1}=p_i-p_{i+1}.
$$

Thus the $x_i$ and $y_i$ are respectively fixed translates of the $p_i$. At the anchor edge their endpoints are support points in direction $e$, so $x_0=y_0=p_0$. Both translations vanish and both summands are completions. By the Krein–Milman theorem the compact nonempty completion face has an extreme point, also extreme in the anchored family. Any Minkowski decomposition of that body can be anchored by translating the selectors of the two summands; their weighted shifts cancel, since the original selector is anchored. Extremality in the anchored family forces the two anchored summands to equal the original. This gives extremality modulo translations.

If each support point $f(u)$ of a reference body lies within $\eta$ of some $p_i$, the support of every completion $B_g$ in direction $u$ is at least $\langle u,f(u)\rangle-\eta$. At $-u$ the same inequality and the width identities give the opposite bound at $u$. The support error is therefore at most $\eta$ in absolute value, and $d_H(B_f,B_g)\le\eta$. In fact, if $x\in B_f$ has nearest point $y$ in $B_g$ at distance greater than $\eta$, convexity gives $\langle x-y,z-y\rangle\le0$ for every $z\in B_g$ by differentiating the squared distance to $y+t(z-y)$ at zero. In direction $(x-y)/\|x-y\|$, the support gap would then exceed $\eta$, a contradiction. Interchange the bodies for the other half of the Hausdorff condition.

*Smooth rounding and a strict gap.*
By Schneider's smoothing theorem [4, Theorem 3.3.1, pp. 158–160 and the width observation on p. 160], support functions of width-one bodies can be approximated uniformly on $U$ by support functions smooth off zero of constant-width bodies. Their widths converge to one, so scaling by the reciprocal width preserves convergence and gives width exactly one. By [4, Corollary 1.7.3, p. 40 and Theorem 1.7.4, p. 41], the gradient of a differentiable support function is its unique support point. Thus the approximating selector is the restriction to $U$ of a $C^2$ (indeed $C^\infty$) vector field off zero. These smoothing and completion results are the two classical inputs to the formal proof.

We can make this approximation slightly more rounded without curvature matrices. For any selector $f$ and $u,v\in U$, put $d=f(u)-f(v)$. The distances to the opposite support points give $\|d+v\|\le1$ and $\|u-d\|\le1$. Squaring and adding yields

$$
 \|d\|^2\le\langle d,u-v\rangle,\qquad
 \|d-(u-v)/2\|\le\|u-v\|/2.
$$

In particular every selector is 1-Lipschitz. Mix the smooth selector with the radius-$1/2$ ball: $F(u)=(1-\theta)f(u)+\theta u/2$, for arbitrarily small $0<\theta\le1$. This is still a smooth selector and can be made arbitrarily close uniformly to $f$, whose range is bounded. It satisfies

$$
\|(F(u)-F(v))-(u-v)/2\|
 \le(1-\theta)\|u-v\|/2.
\tag{2}
$$

The reverse triangle inequality proves injectivity. On a smooth regular unit-sphere curve $u(t)$, put $x(t)=F(u(t))$. Passing to derivatives in (2) gives

$$
 \|x'(t)-u'(t)/2\|\le(1-\theta)\|u'(t)\|/2.
$$

Consequently the continuous quantity

$$
\begin{split}
 g(t)&=\langle x'(t),u'(t)\rangle-\|x'(t)\|^2\\
 &=\|u'(t)\|^2/4-\|x'(t)-u'(t)/2\|^2
 \end{split}
\tag{3}
$$

is strictly positive.

*An embedded projectively dense arc.*
In dimension at least two choose a finite $\delta$-net of $U$, for any $\delta>0$. A real linear functional $\ell$ can be chosen nonzero at every point of the net and at two fixed independent nonzero vectors: a finite union of proper linear hyperplanes cannot fill the dual. Indeed, when adding each further nonzero constraint, add a scalar multiple of a functional nonzero there, avoiding finitely many forbidden values of the scalar. Divide these vectors by their $\ell$-values and deduplicate, obtaining a finite set $S$ in $\ell=1$ containing at least two distinct points. Choose another linear functional $m$ that separates $S$, by avoiding the hyperplanes annihilating the finitely many nonzero differences. Pick $p\ne q$ in $S$ and set $w=(q-p)/(m(q)-m(p))$. Then $\ell(w)=0$, $m(w)=1$, and $B(t)=p+(t-m(p))w$ has $\ell$-value one and $m$-value $t$. Interpolate the vectors $z-B(m(z))$, $z\in S$, at the distinct real nodes $m(z)$ by ordinary coordinatewise Lagrange interpolation. Each vector lies in the common kernel of $\ell,m$, as does the resulting vector polynomial $Y(t)$. Thus $X(t)=B(t)+Y(t)$ passes through $S$ and satisfies $\ell(X(t))=1$, $m(X(t))=t$ for all real $t$.

Normalize $u(t)=X(t)/\|X(t)\|$, shifting the parameter to an interval $[0,L]$ containing the nodes with $L>0$. This is smooth even on the real line. Its $\ell$-coordinate is positive, so no two points are antipodal, and the ratio $m(u(t))/\ell(u(t))$ recovers the shifted parameter, proving injectivity and nonvanishing derivative by the chain rule. Every normalized net node is either its original unit point or its negative. Hence every unit normal is within $\delta$ of one of $\pm u(t)$, $t\in[0,L]$.

*Two offset tracks.*
Fix the arc and the rounded selector $F$. Put $x(t)=F(u(t))$ and $y(t)=F(-u(t))=x(t)-u(t)$. The squared unperturbed cross distance is $D_0(t,h)=\|x(t)-y(t+h)\|^2$. The support inequality gives a maximum at $t$ for $z\mapsto\langle u(t),x(z)\rangle$, so $\langle u,x'\rangle=0$; likewise $\langle u,y'\rangle=0$. Thus $D_0(t,0)=1$ and $\partial_hD_0(t,0)=0$. Differentiating gives

$$
 \begin{split}
 \partial_h^2D_0(t,0)&=2\|y'(t)\|^2-2\langle u(t),y''(t)\rangle\\
 &=-2g(t).
 \end{split}
$$

The last equality follows by differentiating $\langle u,y'\rangle=0$ and using $y'=x'-u'$. Exchanging the tracks replaces $(u,x)$ by $(-u,y)$, which leaves $g$ unchanged by expansion in (3).

For $s>0$ use variable offsets

$$
X_s(t)=x(t)+sg(t)u(t),\qquad Y_s(t)=y(t)-sg(t)u(t).
\tag{4}
$$

The perturbation is proportional to the same $g$ as the quadratic distance loss. Write $A=x(t)-y(t+h)$ and $B=g(t)u(t)+g(t+h)u(t+h)$. The exact squared cross distance is

$$
 D_s(t,h)=D_0(t,h)+2s\langle A,B\rangle+s^2\|B\|^2.
$$

Continuity on a compact enlargement of $[0,L]$ gives uniform continuity of the second $h$-derivative of $D_0$ and of $2\langle A,B\rangle+s\|B\|^2$ for small $h,s$. The latter equals $4g(t)$ at $h=s=0$. Cauchy's mean value theorem applied to $D_0(t,h)-1$ and $h^2$, followed by the ordinary mean value theorem applied to $\partial_hD_0$, gives

$$
 D_0(t,h)-1=\tfrac12 h^2\partial_h^2D_0(t,z)
 \quad\text{for some }0<z<h.
$$

Consequently for any $\kappa>0$, for sufficiently small $h,s>0$ uniformly over $t\in[0,L]$ and both orientations,

$$
\left|D_s(t,h)-\bigl(1+g(t)(4s-h^2)\bigr)\right|
 \le\kappa(h^2+s).
\tag{5}
$$

Take $\kappa\le\min_{[0,L]}g/4$, which is possible by continuity and strict positivity. For $h=\frac32\sqrt{s}$, the main increment is $\frac74sg(t)$, exceeding the error, so $D_s>1$. For $h\ge\frac52\sqrt{s}$ within the chosen local threshold, (5) gives

$$
  D_s-1\le g(t)\bigl(\tfrac{17}4s-\tfrac34 h^2\bigr)<0.
$$

No uniqueness of the crossing is needed. For any signed pair of distinct projective parameters the unperturbed distance is strictly below one. Indeed if $F(v),F(w)$ are distance one, they form the unique diameter pair in direction $F(v)-F(w)$; injectivity of $F$ implies $w=-v$. Same-track pairs are all strictly below one, including coincident points, because the arc has no antipodal repeats. For opposite tracks whose parameter difference is at least the fixed positive local threshold, this strict bound holds uniformly on the compact set of such pairs. These strict inequalities persist under sufficiently small $s$, since the offsets uniformly vanish.

*Sampling and conclusion.*
Write $r=\sqrt{s}$. Start on the positive track at parameter zero. While the remaining interval has length at least $5r/2$, choose by the intermediate value theorem a point on the opposite track with parameter increase in $[3r/2,5r/2]$ and distance exactly one. Each increase is at least $3r/2$, so the procedure stops after finitely many steps; the last parameter is less than $5r/2$ from $L$. For sufficiently small $r$ at least one step occurs. The finite chain has diameter one: adjacent pairs have distance one; same-track pairs and pairs separated beyond the local threshold have distance less than one by compactness. Any opposite-track nonadjacent pair is at least three steps apart and thus has parameter gap at least $9r/2$; if local, its squared distance is less than one by (5).

Every parameter in $[0,L]$ is within $5r$ of two consecutive sampled parameters, including the possibly truncated last interval, hence within $5r$ of each parity. Since $u$ is uniformly continuous and $F$ is 1-Lipschitz, both signed support points at each parameter are approximated uniformly by the corresponding sampled points as $r\to0$. The offset length is at most $s\max_{[0,L]}g$, tending to zero. The $\delta$-net property of the arc, again using the 1-Lipschitz property of $F$, gives approximation of every support point of the rounded body. Choose $\delta$ first, then $r$ for that fixed arc, to make these errors arbitrarily small.

The extreme completion from the first part is therefore arbitrarily close to the rounded body. Choosing smoothing, ball mixing and chain approximation errors each at most $\varepsilon/4$ gives Hausdorff distance less than $\varepsilon$ from the original $K$.

If all vectors in $E$ are collinear, every unit normal is one of two opposite directions. The anchor and the antipodal identity determine the selector uniquely; equivalently every width-one interval is already extreme modulo translations. This includes dimension one and finishes the argument.
$\square$

## Related work and scope
The completion-face argument uses the connected diameter-edge mechanism of Hynd [3]. A prior [Lean development by MattGaiser](https://github.com/MattGaiser/open-math-agents/blob/dbe0a2279dbf9676bf627bdeba08ddf4de74bc3d/proofs/arxiv-2501.16940.lean#L1129), documented on 9 December 2026 for the distinct Hynd curvature conjecture, proves the broader extreme completion theorem for connected diameter networks. The proof here uses that mechanism for finite paths and constructs support-approximating paths near arbitrary bodies. The prior development is not imported or replayed here. We do not claim a new generic extreme-completion theorem or address Schneider's separate curvature-characterization question.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/f9567f85a1be982f491178e987a9e5aad3b6b5cb/results/convex-geometry-and-geometric-probability/schneider-extreme-constant-width-density/lean) verifies the body–selector correspondence, extreme completion of finite chains, rounded-selector estimate, dense arc, variable offsets and alternating chain construction, and the width-one Hausdorff density theorem in all positive finite dimensions.

The two explicit classical inputs are the Euclidean diameter completion theorem [1, Sections 3, 4.9] and normalized smooth support approximation with its support-gradient identity [4, Corollary 1.7.3, Theorems 1.7.4 and 3.3.1]. Their applications in the width-one proof are verified; the two classical results themselves are not formalized here. Extension to other widths is the elementary scaling observation above. The 25 modules were independently replayed; 14 central declarations use only standard Lean axioms, with the two results as explicit premises.

## AI Usage
OpenAI Dot developed the argument, refined the proof and formalized it. Alexey Kravatskiy directed and curated the research.

## AI Reviewers
Independent AI reviewers checked the source question, the mathematical proof, correspondence with Lean and the replay evidence. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/931aef0b0eaae0127db27e21d30cad1e3ae474a2/results/convex-geometry-and-geometric-probability/schneider-extreme-constant-width-density/note.pdf) used a curvature-matrix reparametrization, a smoothed grid arc and a constant offset. The revised proof retains the diameter-chain mechanism, replaces those steps by the centered selector estimate, polynomial arc and variable offset, uses the classical completion and smoothing results explicitly, and adds formal verification. The density theorem is unchanged.

## References

[1] Chan He, Horst Martini, and Senlin Wu. Complete sets in normed linear spaces. *Banach Journal of Mathematical Analysis*, 17:45, 2023. [doi:10.1007/s43037-023-00266-1](https://doi.org/10.1007/s43037-023-00266-1)

[2] Ryan Hynd. The density of Meissner polyhedra. *Geometriae Dedicata*, 218:89, 2024. [doi:10.1007/s10711-024-00933-z](https://doi.org/10.1007/s10711-024-00933-z) · [arXiv:2304.04035v2](https://arxiv.org/abs/2304.04035v2)

[3] Ryan Hynd. On extreme constant width bodies in $\mathbb R^3$. *Discrete & Computational Geometry*, 76:838–865, 2026. [doi:10.1007/s00454-025-00779-6](https://doi.org/10.1007/s00454-025-00779-6) · [arXiv:2501.16940v1](https://arxiv.org/abs/2501.16940v1)

[4] Rolf Schneider. *Convex Bodies: The Brunn–Minkowski Theory*, volume 44 of Encyclopedia of Mathematics and its Applications. Cambridge University Press, first edition, 1993. [doi:10.1017/CBO9780511526282](https://doi.org/10.1017/CBO9780511526282)
