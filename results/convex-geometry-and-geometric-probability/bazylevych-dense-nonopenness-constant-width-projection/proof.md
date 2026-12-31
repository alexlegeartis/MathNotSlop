# Dense non-openness of constant-width projections in every codimension (2006)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 27 December 2026; revised 31 December 2026

## Abstract
We prove the density of non-openness points of Euclidean constant-width orthogonal projection for every $n>m\ge2$ and every fixed positive width, answering the substantive fixed-width form of Lidiya Bazylevych's Question 2 (2006). A small odd support-function perturbation arranges an arc of projected antipodal support points in a translated two-plane, while the lifts of its endpoints have different exterior coordinates. Planar Reuleaux polygon approximation and diameter completion preserve a diameter chain whose lifts must share an exterior coordinate. This obstructs openness in every positive codimension.

For a Euclidean space $E$ and $d>0$, write $\mathcal W_d(E)$ for the space of compact convex bodies of width $d$, with the Hausdorff metric $d_H$. In the source convention, $K-K=d\overline B_E$, where $\overline B_E$ is the closed unit ball. Orthogonal projection preserves this condition. Bazylevych and Zarichnyi ([Bazylevych–Zarichnyi (2006; 2004 preprint)](https://arxiv.org/abs/math/0401060v1); Corollary 2.2 of the 2004 preprint) stated non-openness of the projection from dimension three to two. Theorems 1–2 of Bazylevych ([Bazylevych (2006)](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf)) establish dense non-openness for the planar target, using Reuleaux polygon approximation and the diameter constraint on lifts. Her Question 2 asks for arbitrary target dimension.

> Let $n>m\ge2$. Is the set of points of non-openness of
> $\operatorname{pr}:\mathrm{cw}_d(\mathbb R^n)\to\mathrm{cw}(\mathbb R^m)$
> dense in $\mathrm{cw}_d(\mathbb R^n)$?
> Lidiya Bazylevych, [Question 2 (paraphrased), p. 228](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf#page=4) (2006) ([Bazylevych (2006)](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf)).

The target in the printed question has no fixed-width subscript. If it literally permits all positive widths, then the projection is nowhere open simply because bodies of different widths approach a width-$d$ body by dilation. We prove the stronger, substantive statement with width fixed on both sides.

**Theorem 1.** Let $M$ be an $m$-dimensional linear subspace of $\mathbb R^n$, with $n>m\ge2$, and let $d>0$. The points at which orthogonal projection
$$
 \pi:\mathcal W_d(\mathbb R^n)\longrightarrow\mathcal W_d(M)
$$
is not open are dense in $\mathcal W_d(\mathbb R^n)$.

*Proof.*
Put $Z=M^\perp$. We will approximate an arbitrary body by one whose projected support points along a normal arc lie in a translate of a two-plane. The corresponding support points before projection will not all have the same $Z$-coordinate. We then place nearby planar diameter chains in width-$d$ bodies in $M$, so that these bodies cannot have lifts sufficiently close to the perturbed body.

### Support points and their stability.
For a compact convex body $K$, let $h_K(x)=\max_{p\in K}\langle p,x\rangle$ be its homogeneous support function. The width condition is equivalent to
$$
 h_K(x)+h_K(-x)=d\|x\|,
$$
by the support function of the difference body. If $K$ has width $d$ and $u$ is a unit vector, choose maximizing points $p$ for $u$ and $q$ for $-u$. Then $\langle p-q,u\rangle=d$ and $\|p-q\|\le d$, so $p-q=du$. Fixing one of the two extrema proves uniqueness of the other. Write $p_K(u)$ for the unique support point. In particular,
$$
 p_K(u)-p_K(-u)=du.
 \tag{1}
$$
For $y\in K$, the inequality $\|y-(p_K(u)-du)\|^2\le d^2$ gives the useful squared gap
$$
 \|y-p_K(u)\|^2
 \le 2d\langle p_K(u)-y,u\rangle.
 \tag{2}
$$
It also proves continuity of the support point as a function of $u$: for unit $u'$ the support inequalities give
$\langle p_K(u)-p_K(u'),u\rangle\le d\|u-u'\|$.

We record two uniform consequences. Given $r>0$, define
$$
 \omega(d,r)=\min\{r/2,r^2/(32d)\}.
 \tag{3}
$$
If $B,K$ have width $d$ and $d_H(B,K)<\omega(d,r)$, then
$\|p_B(u)-p_K(u)\|<r$ for every unit $u$. Indeed, let $\eta=\omega(d,r)$. A point $y\in K$ within $\eta$ of $p_B(u)$ has support gap at most $2\eta$: the support values differ by at most $\eta$, by the Hausdorff bound. By (2), $\|y-p_K(u)\|^2\le4d\eta\le r^2/8$, and the triangle inequality gives the assertion.

Similarly, suppose that $A,B$ are width-$d$ bodies in the ambient space, $d_H(A,B)<\omega(d,r)$, $u\in M$ is a unit vector, and $x\in B$ satisfies
$$
 \|\pi x-p_{\pi A}(u)\|<\omega(d,r).
$$
Then $\|x-p_A(u)\|<r$. To see this, choose $y\in A$ with $\|x-y\|<\eta$. Orthogonal projection is contractive, so the support gap of $y$ in direction $u$ is at most $2\eta$, since $\pi p_A(u)=p_{\pi A}(u)$ by uniqueness. The same squared-gap estimate proves the claim. These bounds require no smoothness.

### Constructing the normal arc.
Fix $A_0\in\mathcal W_d(\mathbb R^n)$ and $\varepsilon>0$. Start with a width-$d$ body $A_1$ within $\varepsilon/2$ of $A_0$, whose support function $H$ is $C^3$ off zero and has a strictly positive tangential Hessian bound
$$
 D^2H(x)[y,y]\ge c\|y\|^2
 \quad(\|x\|=1,\ y\perp x)
$$
for some $c>0$. The classical approximation theorem of Grinberg and Zhang ([Grinberg–Zhang (1999)](https://doi.org/10.1112/S0024611599001653); Theorem 5.4, p. 96) supplies such bodies. More explicitly, rotation convolution of the support function preserves the width identity; adding a small ball makes the spherical curvature matrix strictly positive. If the added radius is $a$, rescaling by $d/(d+2a)$ restores the width $d$ and tends to the identity. The restriction of the homogeneous Hessian to the unit-sphere tangent space is this curvature matrix, and its positive minimum over the compact unit tangent bundle gives $c$.

Choose a unit $u\in M$. Let $B=D^2H(u)$ be the symmetric bilinear Hessian. On $M\cap u^\perp$ its compression is self-adjoint, so it admits a unit eigenvector $v$. This subspace is nonzero because $m\ge2$. Put $L=\operatorname{span}(u,v)$ and $W=M\cap L^\perp$. Then $B[v,w]=0$ for every $w\in W$. Choose a unit $z\in Z$.

We modify the support function in the affine chart $u+w$ with $w\perp u$, replacing it near $w=0$ by the polynomial
$$
 H(u)+DH(u)[w]+\tfrac12 B[w,w]
      +\kappa\langle v,w\rangle\langle z,w\rangle,
 \tag{4}
$$
where $\kappa$ is small but $B[v,z]+\kappa\ne0$. The eigenvector makes the $W$-gradient constant along $w=tv$; the mixed term gives a nonzero slope in its $z$-coordinate. To retain convexity, we must realize this exact polynomial by an arbitrarily small global $C^2$ change.

Write $T(w)=H(u)+DH(u)[w]+\tfrac12 B[w,w]$ and $e(w)=T(w)-H(u+w)$. On a sufficiently small ball $\|w\|\le a$ about $0$, Taylor's estimate gives, for some $K_0>0$,
$$
 |e(w)|\le K_0\|w\|^3,\quad
 \|De(w)\|\le K_0\|w\|^2,\quad
 \|D^2e(w)\|\le K_0\|w\|.
$$
Indeed, integrate the bound on $D^3H$ along the segment from $u$ to $u+w$ first for the Hessian, then for the gradient and value. The remainder and its first two derivatives vanish at zero. Take a smooth cutoff $\chi_b$, equal to one for $\|w\|\le b$ and zero for $\|w\|\ge2b$, with $0\le\chi_b\le1$ and derivative bounds $C_0/b$ and $C_0/b^2$, respectively, for a fixed $C_0\ge1$. This is a fixed smooth bump rescaled by $b$.

Set $\rho=\min(\varepsilon/4,c/36)$, $\tau=\rho/(100(C_0+1))$, choose $\kappa\in\{\tau,-\tau\}$ with $B[v,z]+\kappa\ne0$, and choose $b>0$ with
$$
 b\le\min\{1/4,a/4,\tau/(K_0+1)\}.
$$
Define the function on the ambient vector space
$$
 f(w)=\chi_b(w)\big(e(w)+\kappa\langle v,w\rangle\langle z,w\rangle\big).
$$
It is understood to be zero off the cutoff support. Put $S=K_0b+|\kappa|\le2\tau$. For $\|w\|\le2b$, the function in parentheses and its first two derivatives have respective bounds $8Sb^2,4Sb,2S$. The product rule thus gives bounds
$$
 |f|\le8Sb^2,\quad
 \|Df\|\le(4+8C_0)Sb,\quad
 \|D^2f\|\le(2+16C_0)S.
$$
The same bounds hold outside the support, with zero there. They are all at most $20(C_0+1)S\le\rho$. In particular $f$ is $C^2$ everywhere and equals $e(w)+\kappa\langle v,w\rangle\langle z,w\rangle$ for $\|w\|\le b$.

For $x$ in the ambient space let $\lambda(x)=\langle u,x\rangle$. Lift the change by the signed perspective
$$
 P(x)=
 \begin{cases}
 \lambda(x) f(x/\lambda(x)-u),&\lambda(x)\ne0,\\
 0,&\lambda(x)=0.
 \end{cases}
$$
This is positively homogeneous and odd, because $x/\lambda(x)$ is unchanged by $x\mapsto-x$. It is $C^2$ off the origin: near a nonzero point of the equator $\lambda=0$ the chart argument has large norm, so $P$ vanishes locally. In the chart $x=u+w$, $w\perp u$, it equals $f(w)$.

For clarity, we bound its ambient derivatives at every unit $x$. Where $\lambda(x)\ne0$, write $q=x/\lambda(x)$ and $J_x a=a-\lambda(a)q$ for a vector $a$. Differentiation gives
$$
\begin{aligned}
 DP(x)[a]&=\lambda(a)f(q-u)+Df(q-u)[J_x a],\\
 D^2P(x)[a,b']&=\frac{D^2f(q-u)[J_x a,J_x b']}{\lambda(x)}.
\end{aligned}
$$
For the second identity, use $Dq(x)[b']=J_x b'/\lambda(x)$; the two first-derivative terms cancel. The formulas hold for either sign of $\lambda$. If $\|q-u\|\le1$, then $\|q\|\le2$, so $1/2\le|\lambda(x)|\le1$ and $\|J_x a\|\le3\|a\|$. For $\|q-u\|>1$ the cutoff vanishes on a neighborhood, since $2b\le1/2$; the equator case is zero as well. Hence on the whole unit sphere,
$$
 |P|\le\rho,\qquad \|DP\|\le4\rho,\qquad \|D^2P\|\le18\rho.
 \tag{5}
$$

Set $G=H+P$. Its tangential Hessian is nonnegative by (5) and $18\rho\le c/2$. Positive homogeneity makes the radial direction a null direction of the Hessian, by differentiating Euler's identity; the tangential bound therefore gives nonnegative Hessian in all directions away from zero (scale from the unit sphere). Oddness gives $G(x)+G(-x)=d\|x\|$. Thus $G$ is convex along every line avoiding zero, and on a line through zero the one-sided slopes are ordered by the last identity. Continuity at zero follows from homogeneity and boundedness on the sphere, so $G$ is convex everywhere.

For completeness, put $A=\{p:\langle p,x\rangle\le G(x)\text{ for all }x\}$. This is a closed convex bounded set: boundedness follows by testing every unit direction, and for $x\ne0$, the gradient $\nabla G(x)$ belongs to $A$ by the convex supporting inequality and Euler's identity. It attains $G(x)$ at direction $x$, so $A$ is nonempty and has support function $G$. The width identity gives $A-A=d\overline B$, hence $A\in\mathcal W_d(\mathbb R^n)$. The support changes by at most $\rho$ on unit directions, so $d_H(A,A_1)\le\rho$: if a point is farther than $\rho$ from the other body, the unit direction from its nearest point in the other body gives a support-value difference greater than $\rho$. Thus $d_H(A,A_0)<\varepsilon$.

Set $C=\pi A$, $R=\operatorname{pr}_L C$, and
$$
 u(t)=\frac{u+tv}{\|u+tv\|},\qquad 0\le t\le b/2.
$$
By construction $G(u+w)$ equals (4) when $w\perp u$ and $\|w\|\le b$. For any $X\perp u$ the support-point inequality along $u+tv+sX$ at small positive and negative $s$ yields
$$
 \langle p_A(u(t)),X\rangle
 =DH(u)[X]+t\big(B[v,X]+\kappa\langle z,X\rangle\big).
$$
Indeed the support point in direction $u(t)$ is also the maximizing point for $u+tv$; subtract the value at $s=0$, divide by $s$ on either side, and use the exact polynomial's directional derivative. For $X\in W$, this expression is independent of $t$. For $X=z$ its slope is nonzero. The projections of a support point in direction $u(t)$ onto $M$ and $L$ are their unique corresponding support points. Consequently, for a fixed $w_0\in W$,
$$
 p_C(u(t))=p_R(u(t))+w_0
 \quad(0\le t\le b/2).
 \tag{6}
$$
By (1), the same identity holds for $-u(t)$. The exterior coordinates of $p_A(u(0))$ and $p_A(u(b/2))$ differ, as their $z$-components differ.

### Planar approximation and a diameter chain.
Let $I=[0,b/2]$. Bazylevych ([Bazylevych (2006)](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf); p. 227), citing Blaschke ([Blaschke (1915)](https://doi.org/10.1007/BF01458221)), recalls that planar Reuleaux polygons of fixed width $d$ are dense in $\mathcal W_d(L)$. Such a polygon $R'$ has a finite pinching set $V_0$ of boundary points, meeting every diameter. Choose $R'$ as close as desired to $R$. For each $q_0\in V_0$, the sets
$$
 \{t\in I:p_{R'}(u(t))=q_0\},\qquad
 \{t\in I:p_{R'}(-u(t))=q_0\}
$$
are closed by continuity of support points. Together they cover the connected interval $I$ by (1) and the pinching property.

In any finite closed cover of a connected set, two points can be joined by a finite sequence of points such that successive points share a cover member. Indeed, the reachable set from the first point is the union of cover members that it meets: within any such member each point is reachable in one more step. No other member intersects it. Thus the reachable set and its complement are finite unions of closed sets, and connectedness gives the assertion. Apply this to $I$, connecting $0$ to $b/2$. The antipodal diameter pairs at two successive parameters share a pinching vertex and hence yield a finite path of diameter edges joining the two positive support points.

Let $F\subset M$ consist of all points
$$
 p_{R'}(u(t))+w_0,\quad p_{R'}(-u(t))+w_0
 \qquad(t\in I).
$$
It has diameter exactly $d$ and contains the finite path between
$p=p_{R'}(u(0))+w_0$ and $q=p_{R'}(u(b/2))+w_0$. Every vertex has a diameter neighbor. Given $\eta>0$, choose $d_H(R',R)<\omega(d,\eta)$. The support-point stability following (3), together with (6) and its antipodal version, shows that every point of $F$ is within $\eta$ of $C$, and $p,q$ are within $\eta$ of $p_C(u(0)),p_C(u(b/2))$, respectively. We use the entire endpoint set, not just its finite connecting path, in the next step.

### Diameter completion with Hausdorff control.
Pick any diameter pair $a_1,a_2$ in $C$ and set $c_0=(a_1+a_2)/2$. The parallelogram identity gives, for every $y\in C$,
$$
 \|y-c_0\|^2
 =\tfrac12\big(\|y-a_1\|^2+\|y-a_2\|^2\big)-d^2/4
 \le 3d^2/4.
$$
In particular $\|y-c_0\|\le9d/10$. For $0<\delta\le1$, shrink $C$ to
$C_\delta=(1-\delta)C+\delta c_0$. Choose $\eta\le\delta d/10$ in the preceding construction. If $x\in F$ and $y\in C$, choose $x'\in C$ within $\eta$ of $x$; then
$$
 \begin{split}
 \|x-((1-\delta)y+\delta c_0)\|
 &\le\eta+(1-\delta)\|x'-y\|+\delta\|x'-c_0\|\\
 &\le d+\eta-\delta d/10\le d.
 \end{split}
$$
Thus $C_\delta\cup F$ has diameter exactly $d$: pairs within each subset have distance at most $d$, and $F$ contains a diameter pair. The classical Euclidean diameter-completion theorem gives a body $D\in\mathcal W_d(M)$ containing this union, by the Pál–Lebesgue result and the equivalence of complete sets and constant-width bodies in Euclidean spaces; see ([Eggleston (1965)](https://doi.org/10.1007/BF02759749)) and ([He–Martini–Wu (2023)](https://doi.org/10.1007/s43037-023-00266-1); introduction and Section 4.9).

Every such $D$ satisfies
$$
 d_H(D,C)\le\delta d.
 \tag{7}
$$
In one direction, each $y\in C$ is at distance at most $\delta d$ from its shrunken point in $D$. Conversely take $x\in D\setminus C$ with nearest point $y\in C$. For $u'=(x-y)/\|x-y\|$, the nearest-point variational inequality makes $y=p_C(u')$. The opposite support point is $y'=y-du'$ by (1). Then $\|x-y'\|=\|x-y\|+d$. Its shrunken point in $C_\delta$ is within $\delta d$ of $y'$, and at most $d$ from $x$ because both belong to $D$. The triangle inequality gives $\|x-y\|\le\delta d$. This proves (7).

### The contradiction to openness.
Write $x_0=p_A(u(0))$ and $y_0=p_A(u(b/2))$, and let $r=\|\operatorname{pr}_Z(x_0-y_0)\|/3>0$. Suppose projection were open at $A$. For $e_0=\omega(d,r)>0$, there would exist $s_0>0$ such that every body within $s_0$ of $C$ has a width-$d$ lift within $e_0$ of $A$. Take $\delta=\min(1/2,s_0/(2d))$ and $\eta=\min(e_0/2,\delta d/20)$ above. By (7), the completion $D$ is within $s_0$ of $C$. Let $B$ be the resulting lift and choose $x,y\in B$ projecting to $p,q\in F$, respectively. For any diameter edge $p',q'$ in $F$, every pair of lifts $x',y'$ satisfies
$$
 d^2\ge\|x'-y'\|^2=d^2+\|\operatorname{pr}_Z(x'-y')\|^2 .
$$
So all lifts of the endpoints of that edge have the same exterior coordinate. The finite path of diameter edges gives
$\operatorname{pr}_Z x=\operatorname{pr}_Z y$ (if the path has length zero, use a diameter neighbor). But the lift-stability estimate following (3) applies at both endpoint directions, because $d_H(A,B)<e_0$ and the projected endpoint errors are less than $\eta\le e_0/2$. It yields $\|x-x_0\|<r$ and $\|y-y_0\|<r$. Hence the distance between the exterior coordinates of $x_0,y_0$ is less than $2r$, contradicting its definition as $3r$. The body $A$ is a non-openness point, arbitrarily close to $A_0$, as required.
□

## Relation to earlier work
The planar-target case and the diameter-edge obstruction come from Bazylevych's work ([Bazylevych (2006)](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf)); the earlier non-openness statement of Bazylevych and Zarichnyi ([Bazylevych–Zarichnyi (2006; 2004 preprint)](https://arxiv.org/abs/math/0401060v1)) is not a density theorem in arbitrary target dimension. Our extension combines the local support perturbation producing (6) with the shifted planar chain and controlled diameter completion. We make no claim about Question 1, a characterization of all non-openness points, or analogous questions in general normed spaces.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/091c20fa2b84a4c8d4468b954843b3693c21cb5e/results/convex-geometry-and-geometric-probability/bazylevych-dense-nonopenness-constant-width-projection/lean) verifies the full theorem for actual finite-dimensional real inner-product spaces, including equivalence with the source difference-body condition, orthogonal projection and both target conventions. It proves the local Taylor patch, signed perspective derivative estimates, support-function criterion, finite closed-cover chain, completion Hausdorff bound and the lift obstruction. Exactly three established results are supplied as explicit theorem inputs: width-preserving smooth positive-curvature approximation ([Grinberg–Zhang (1999)](https://doi.org/10.1112/S0024611599001653)), Euclidean diameter-completion existence ([Eggleston (1965)](https://doi.org/10.1007/BF02759749); [He–Martini–Wu (2023)](https://doi.org/10.1007/s43037-023-00266-1)), and density of planar Reuleaux polygons with finite pinching sets ([Bazylevych (2006)](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf); [Blaschke (1915)](https://doi.org/10.1007/BF01458221)). Their precise applications are checked; they are not reproved in Lean. No other nonstandard premises are assumed. The earlier Tau Ceti library already formalizes [support-function attainment](https://github.com/TauCetiProject/TauCeti/blob/6c82dc346a050aea55607fb0893b6f43e66bc70a/TauCeti/Analysis/Convex/SupportFunction.lean#L374) and the [width–difference-body identity](https://github.com/TauCetiProject/TauCeti/blob/b704d89c385cea4afe743ccdd4e5dfa6dd391fbb/TauCeti/Analysis/Convex/Width.lean#L153); these are related formalized ingredients, not proofs of Question 2.

## AI Usage
OpenAI Dot developed the support-function and chain construction, searched the related literature, prepared the exposition and formalized the revised proof in Lean.

## AI Reviewers
Separate OpenAI Dot reviewers checked the source question, mathematical proof and formal statements, and freshly replayed all thirty-one Lean modules, including checking the three external theorem inputs. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/convex-geometry-and-geometric-probability/bazylevych-dense-nonopenness-constant-width-projection/note.pdf) used cancellation of a varying transverse support gradient, a finite mesh of pinching intervals and a support-function estimate for completions. The revision uses the full Taylor patch, a finite closed-cover path and a diameter midpoint with quantitative support-point and Hausdorff estimates. It matches the Lean proof; the theorem is unchanged.

## References

- L. E. Bazylevych and M. M. Zarichnyi. *On convex bodies of constant width*. Topology and its Applications, 153(11):1699–1704, 2006. [DOI](https://doi.org/10.1016/j.topol.2004.08.025) · [arXiv:math/0401060v1](https://arxiv.org/abs/math/0401060v1)
- Lidiya Bazylevych. *[Openness points of the projection map of convex bodies of constant width](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf)*. Visnyk Lviv Univ., Ser. Mech.-Math., 66:225–229, 2006.
- Wilhelm Blaschke. *Konvexe Bereiche gegebener konstanter Breite und kleinsten Inhalts*. Mathematische Annalen, 76(4):504–513, 1915. [DOI](https://doi.org/10.1007/BF01458221)
- H. G. Eggleston. *Sets of constant width in finite dimensional Banach spaces*. Israel Journal of Mathematics, 3(3):163–172, 1965. [DOI](https://doi.org/10.1007/BF02759749)
- Eric Grinberg and Gaoyong Zhang. *Convolutions, transforms, and convex bodies*. Proceedings of the London Mathematical Society, 78(1):77–115, 1999. [DOI](https://doi.org/10.1112/S0024611599001653)
- Chan He, Horst Martini and Senlin Wu. *Complete sets in normed linear spaces*. Banach Journal of Mathematical Analysis, 17(3):45, 2023. [DOI](https://doi.org/10.1007/s43037-023-00266-1)
