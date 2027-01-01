# No elementary formula for Synge’s Poncelet point (1991)

Note 676. Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 1 January 2027.

**Abstract.** We prove that the horizontal coordinate of the limit of the incircle-contact iteration of an isosceles triangle is differentially transcendental as a function of its apex angle. This rules out a uniform elementary formula for the Poncelet point in terms of the initial vertices, answering the question of Synge recorded by Croft, Falconer and Guy (1991) in the elementary-function interpretation of finite terms.

Given a triangle, replace it by the triangle whose vertices are its three incircle contact points, and repeat. The triangles converge to a single point, called the Poncelet point. In Problem B25, Croft, Falconer and Guy [2, pp. 77–78] record Synge's question whether this point can be specified in finite terms from the initial vertices, citing Problem 69 of Moser and Pach's 1985 notes (the reference [MP] on p. xii). The question does not specify the permitted function class.

The contact-angle recurrence was already given by Hitt and Zhang [5, Example 2.1, p. 22], and Ismailescu and Jacobs [6, Theorem 2, pp. 171–172] record both the radius bound and the unresolved limit question. We use the recurrence in an isosceles family to obtain a scaling equation for the limit. Its pole structure obstructs differential algebraicity.

**Theorem.** For $0<A<\pi$, start with vertices $(1,0)$ and $(-\cos A,\pm\sin A)$. The incircle-contact iteration converges to $(X(A),0)$, where $X$ is real analytic and differentially transcendental over $\mathbb C(A)$. No nonzero differential polynomial relation over that field holds on any nonempty open subinterval. In particular, no uniform elementary formula in the original vertex coordinates gives the Poncelet point for every triangle.

*Proof.* Put $\theta=\pi/6$, $z=A/2-\theta$ and $t=-1/2$. In a unit circumcircle with apex on the right, let $\phi$ denote the half-apex angle. With $s=\sin\phi$ and $c=\cos\phi$, the vertices are $(1,0),(2s^2-1,\pm 2sc)$. The triangle is the intersection of the three halfplanes 

$$
x\ge 2s^2-1,\qquad sx\pm cy\le s.
$$

 The side normals have unit length. Equating the three signed distances to the sides gives the unique incenter $(u,0)$ with $u=2s-1$ and radius $r=2s(1-s)>0$. The disk lies in each halfplane, by Cauchy–Schwarz, and its three contact points are 

$$
(u-r,0),\qquad (u+rs,\pm rc).
$$

 They are the base midpoint and the two perpendicular feet, lying on the side segments. The contact triangle has apex on the left. After reflection, normalization to its own unit circumcircle gives the right apex and base coordinates $(-s,\pm c)$. Its half-apex angle is $\phi'=(\pi/2-\phi)/2$ since $\cos(2\phi')=s$ and $\sin(2\phi')=c$.

Thus the half-apex angle at step $n$ is $\phi_n=\theta+t^n z$, the solution of $\phi_{n+1}=\pi/4-\phi_n/2$. All these angles lie in $(0,\pi/2)$. Let $x_n,R_n$ be the horizontal circumcenter coordinate and radius. With $x_0=0,R_0=1$, the exact dynamics are 

$$
R_{n+1}=R_n r(\phi_n),\qquad
x_{n+1}-x_n=(-1)^n R_n u(\phi_n).
$$

 As $0<r(\phi_n)\le 1/2$ and $|u(\phi_n)|<1$, the center increments are absolutely summable and $R_n\to 0$. All vertices tend to $(\lim x_n,0)$.

To express this limit, let $P(\phi)=2\sin\phi\cos^3\phi$. The angle rule gives 

$$
P(\phi')=\tfrac12\cos\phi(1+\sin\phi),
\qquad P(\phi)=2r(\phi)P(\phi').
$$

 Consequently $R_n=2^{-n}P(\phi_0)/P(\phi_n)$. Define 

$$
g(z)=\frac{2\sin(\theta+z)-1}{2\sin(\theta+z)\cos^3(\theta+z)},
\qquad S(z)=\sum_{n\ge0}t^n g(t^n z).
$$

 Then $X(A)=P(\theta+z)S(z)$. The series tail converges locally normally since $g$ is analytic near zero and $|t|<1$. The finitely many remaining terms are analytic near each real $z$ with $0<A<\pi$, so the limit is analytic there.

Reindexing the normally convergent series twice gives near zero 

$$
4S(4z)-S(z)=4g(4z)-2g(-2z).
$$

 Introduce the meromorphic function $H$ to cancel the cubic pole terms in the resulting difference, and set 

$$
H(z)=-\frac{\cos(z-\pi/3)}{2\sin^3(z-\pi/3)},
\qquad V(z)=z(S(z)-H(z)).
$$

 Let $D=z\,d/dz$, $\sigma f(z)=f(4z)$ and 

$$
K=\bigcup_{j\ge0}\mathbb C(z,e^{iz/4^j}).
$$

 Then $\sigma V-V=B\in K$, where 

$$
B(z)=z\big[4g(4z)-2g(-2z)-4H(4z)+H(z)\big].
$$

 Here $K$ is a nested union because $e^{iz/4^j}=(e^{iz/4^{j+1}})^4$. Its elements lie in the field of meromorphic germs at zero, which we take as the ambient difference-differential field. The chain rule gives $D\sigma=\sigma D$. The field $K$ is stable under $D$, and $\sigma$ is an automorphism with inverse $f(z)\mapsto f(z/4)$. A fixed meromorphic germ has only its constant Laurent coefficient, since $4^k\ne1$ for every nonzero integer $k$; thus $K^\sigma=\mathbb C$, an algebraically closed field.

We apply Singer's additive criterion as stated by Dreyfus, Hardouin and Roques [3, Proposition 2.6, p. 2220]. If $V$ were differentially algebraic over $K$, it would give a nonzero constant-coefficient operator $L(D)=\sum_{i=0}^r a_i D^i$ with $a_r\ne0$ and $f\in K$ satisfying 

$$
L(D)B=f-\sigma f.\tag{1}
$$

 The sign is changed by replacing $f$ with $-f$. If $V$ is the zero germ, the same conclusion holds with $B=0,L=1,f=0$. Both sides of (1) are meromorphic on $\mathbb C$, so equality as germs gives a global meromorphic identity. We show that this identity is impossible.

Let $x_n=(4\pi/3)4^n$ for $n\ge0$. At each $x_n$ the periodic factors in $B$ have the same phase. Specifically, 

$$
g(x_n+w)=g(-2x_n+w)=\frac{2\cos w+1}{2\cos w\sin^3w},
\qquad H(x_n+w)=-\frac{\cos w}{2\sin^3w}.
$$

 Writing $c=\cos w$, $C_2=2c^2-1$ and $C_4=8c^4-8c^2+1$, double-angle identities give 

$$
B(x_n+w)=(x_n+w)\frac{J(c)}{\sin w},
\qquad
J(c)=\frac{8c^6-4c^4-3c^2+1}{cC_2 C_4}.\tag{2}
$$

 Indeed, after factoring $(x_n+w)/\sin^3 w$ from the defining expression for $B$, the remaining rational factor is 

$$
\frac{2(C_4+1)^2}{C_4(4cC_2)^3}
+\frac{2C_2+1}{C_2(2c)^3}-\frac c2
=(1-c^2)J(c).
$$

 All the other denominator factors are nonzero near $w=0$. Since $J(1)=2$, $B$ has a simple pole at every $x_n$, of residue $2x_n$.

For a local expression $U(w)/w^h$ with $U$ analytic, application of the Euler derivation gives the next numerator 

$$
(x_n+w)(wU'(w)-hU(w))
$$

 over $w^{h+1}$. In particular, putting $\ell=r+1$ and $C=2a_r(-1)^r r!\ne0$, the highest pole coefficient of $L(D)B(x_n+w)$, at $w^{-\ell}$, is $C x_n^\ell$.

Choose $j$ so that $f(z)=P_*(z,e^{iz/4^j})/Q_*(z,e^{iz/4^j})$, with $P_*,Q_*$ bivariate polynomials and a nonzero denominator function. On the progression $x_{n+j}$ the exponential equals the same value $\omega=e^{4\pi i/3}$. Thus the translated numerator and denominator, 

$$
P_*(x+w,\omega e^{iw/4^j}),\qquad
 Q_*(x+w,\omega e^{iw/4^j}),
$$

 have Taylor coefficients in $w$ that are polynomials in $x$. Some denominator coefficient polynomial must be nonzero: otherwise at an actual progression point every Taylor coefficient would vanish, forcing the entire denominator function to vanish identically. Let $h$ be the first such coefficient index, and write $q_h$ for that polynomial.

For progression points outside the finite zero set of $q_h$, the denominator is $w^h$ times an analytic function with value $q_h(x)$ at zero. Write $N_x(w)=w^h f(x+w)$. The Taylor coefficients $n_k(x)$ of this regularized quotient are rational functions of $x$. In fact, if $d_i(x)=q_{h+i}(x)$ are the coefficients of the regularized denominator and $p_i(x)$ those of the numerator, multiplication of power series gives 

$$
d_0(x)n_k(x)+\sum_{i=0}^{k-1}n_i(x)d_{k-i}(x)=p_k(x).
$$

 Induction yields $n_k(x)=A_k(x)/d_0(x)^{k+1}$ with polynomial $A_k$.

Apply (1) at all progression points for which $d_0(x)d_0(4x)\ne0$. Its right side has pole order at most $h$, so $h\ge\ell$. After multiplying by $w^h$, compare Taylor coefficients of degree $k=h-\ell$. Using $w^h f(4x+4w)=4^{-h}N_{4x}(4w)$, we get 

$$
n_k(x)-4^{-\ell}n_k(4x)=C x^\ell.
$$

 Consequently the rational function 

$$
F(X)=\frac{A_k(X)}{d_0(X)^{k+1}X^\ell}
$$

 satisfies $F(X)-F(4X)=C$ at infinitely many distinct $x$, hence identically. Write $F=P_1/Q_1$ with $Q_1\ne0$. If $P_1=0$ we already have a contradiction; otherwise clearing denominators gives 

$$
P_1(X)Q_1(4X)-P_1(4X)Q_1(X)=C Q_1(X)Q_1(4X).
$$

 Let $m=\deg P_1$ and $d=\deg Q_1$. If $m>d$, the leading coefficient on the left is $p_m q_d(4^d-4^m)\ne0$, so the degree $m+d$ is larger than the degree $2d$ on the right. If $m<d$, the left has degree at most $m+d<2d$. If $m=d$, the leading terms on the left cancel, again leaving degree less than $2d$. Each case contradicts $C\ne0$. This excludes (1), so $V$ is differentially transcendental over $K$.

Finally, 

$$
V(z)=z\left(\frac{X(2(z+\theta))}{P(\theta+z)}-H(z)\right).
$$

 If $X$ were differentially algebraic, the invertible affine change of variable and enlargement from $\mathbb C(z)$ to $K$ would preserve that property. Over $K$, multiplying the derivation by the nonzero field element $z$ does not change the fields generated by all derivatives: repeated Leibniz and the inverse rule $d/dz=z^{-1}D$ give both inclusions. Differentially algebraic elements are closed under arithmetic with coefficients in the base differential field, by the finite-transcendence-degree criterion; see [1, §3.2, Lemma 3.4 and Propositions 3.6–3.7, arXiv v2 PDF]. Since $P(\theta+z)$ is nonzero near zero, these facts would make $V$ differentially algebraic, a contradiction.

A nonzero differential polynomial relation on any real open subinterval would extend, after clearing rational coefficient denominators, along the real-analytic interval by the identity principle, hence to the germ at the equilateral triangle. The vertex coordinates are trigonometric polynomials in $A$. Elementary expressions in them are differentially algebraic on any nonsingular open interval of definition, by the same closure facts and composition. Thus a uniform elementary formula for the point is impossible. ◻

## Related work and scope

The earlier recurrence and convergence do not determine the position of the limit. Hitt and Zhang [5, p. 22] attribute earlier treatments of the angle recurrence to Abbot and Jones. Ismailescu and Jacobs [6, §4, p. 183] also explicitly leave the limiting point open.

Halbeisen and Hungerbühler [4, §5, pp. 569–570] obtain a triangle center by a different projective conic iteration. For the normalized circumcircle $G_0=\operatorname{diag}(1,1,-1)$ and incircle $G_1$ with center $(u,0)$ and radius $r$, their next conic $G_1G_0^{-1}G_1$ has unequal quadratic coefficients $1-u^2$ and $1$ in the two coordinates if $u\ne0$. It is then not a circle. The iteration here uses an ordinary Euclidean incircle at every step. Our conclusion excludes elementary and, more generally, differentially algebraic expressions in the angle, not arbitrary special functions or individual numerical values.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/69e8c4e061cf4976c66c55d8de8ab1a60760b77f/results/geometry/synge-poncelet-no-elementary-formula/lean) verifies the actual Euclidean incircle and contact geometry for every admissible isosceles triangle, convergence of each vertex, the analytic series and exact scaling relation, the unconditional rational no-coboundary argument, and the differential-transcendence conclusion relative to three explicit established inputs: Singer's additive telescoping criterion [3, Proposition 2.6], the differential-algebraic base extension and change of derivation, and closure under arithmetic with base coefficients [1, §3.2, arXiv v2 PDF]. It also proves the obstruction to polynomial differential relations on interior real subintervals. The elementary-expression corollary uses the classical composition and closure facts, not a formal elementary-expression grammar.

Relevant earlier Lean work in *hgt* includes proofs of the generic [additive telescoping criterion](https://github.com/michael-haufschild-gib/hgt/blob/91a38b5b3060bbbdaed0a14cd29e50829f94955b/formal/GaloisForLFunctions/HTGeometry/IndefiniteSumDifferentialDependence.lean#L56), [derivation rescaling](https://github.com/michael-haufschild-gib/hgt/blob/4d65554ba48c874fdbbc91c64745bba5a5674191/formal/GaloisForLFunctions/HTGeometry/ScaledDerivationTransfer.lean#L19) and [base extension and differential-field arithmetic](https://github.com/michael-haufschild-gib/hgt/blob/0ba2cfc36d5e0f49b9dd184777e2a0fe71dd0cb0/formal/GaloisForLFunctions/HTGeometry/FiniteDifferentialCircuitBoundary.lean#L50). Those proofs use different interfaces and do not establish the present germ adapters, geometry or pole obstruction; they are not imported here. All 27 modules were independently replayed successfully; the 18 reported declarations use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the limit-series and differential-algebraic argument, revised the proof and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior work and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The scaling obstruction now uses a local rational no-coboundary argument in place of the earlier dyadic residue summation, and explicitly treats every interior subinterval. The geometric model and principal conclusion are unchanged. See the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/90369950cbca301709963b9eab7aee8a7e1c8532/results/geometry/synge-poncelet-no-elementary-formula/note.pdf).

## References

[1] Rida Ait El Manssour, Anna-Laura Sattelberger, and Bertrand Teguia Tabuguia. D-Algebraic Functions. *Journal of Symbolic Computation*, 128:102377, 2025. [doi:10.1016/j.jsc.2024.102377](https://doi.org/10.1016/j.jsc.2024.102377) [arXiv:2301.02512v2](https://arxiv.org/abs/2301.02512v2)

[2] Hallard T. Croft, Kenneth J. Falconer, and Richard K. Guy. *Unsolved Problems in Geometry*. Springer, 1991. [doi:10.1007/978-1-4612-0963-8](https://doi.org/10.1007/978-1-4612-0963-8)

[3] Thomas Dreyfus, Charlotte Hardouin, and Julien Roques. Hypertranscendence of Solutions of Mahler Equations. *Journal of the European Mathematical Society*, 20(9):2209–2238, 2018. [doi:10.4171/JEMS/810](https://doi.org/10.4171/JEMS/810) [arXiv:1507.03361v3](https://arxiv.org/abs/1507.03361v3)

[4] Lorenz Halbeisen and Norbert Hungerbühler. The Exponential Pencil of Conics. *Beiträge zur Algebra und Geometrie*, 59(3):549–571, 2018. [doi:10.1007/s13366-017-0375-1](https://doi.org/10.1007/s13366-017-0375-1)

[5] L. Richard Hitt and Xin-Min Zhang. Dynamic Geometry of Polygons. *Elemente der Mathematik*, 56(1):21–37, 2001. [doi:10.1007/S000170050086](https://doi.org/10.1007/S000170050086)

[6] Dan Ismailescu and Jacqueline Jacobs. On Sequences of Nested Triangles. *Periodica Mathematica Hungarica*, 53(1–2):169–184, 2006. [doi:10.1007/s10998-006-0030-3](https://doi.org/10.1007/s10998-006-0030-3)
