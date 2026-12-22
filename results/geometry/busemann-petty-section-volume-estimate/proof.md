# Statement

Let $K=-K$ be a convex body in $\mathbb R^n$, $n\geq3$, and put $A_K(u)=|K\cap u^\perp|_{n-1}$, $u\in S^{n-1}$. Busemann and Petty posed the following question and suggested that derivatives of $A_K$ might be needed (Busemann and Petty 1956).

> “To find an estimate from above for $V$ in terms of $A(u)$ such that the equality sign characterizes the ellipsoids.” *Busemann and Petty, Problem 3, p. 90 (1956)*

Write $\kappa_j$ for the volume of the Euclidean unit $j$-ball, and use probability surface measure $\omega$ on $S^{n-1}$. For even $n=2m$ define $$P_n(s)=\prod_{j=0}^{m-2}\left(1+
 \frac{s}{(2j+1)(n-3-2j)}\right).$$ Set $Q_n=P_n$ for even $n$, set $Q_3(s)=1+s/2$, and set $Q_n(s)=P_{n+1}((n-1)s/(n-2))$ for odd $n\geq5$. For $a$ on $S^{n-1}$, write $a_l$ for its degree-$l$ spherical harmonic component and define $$\mathcal E_n(a)=\sum_{l\geq0}Q_n(l(l+n-2))\|a_l\|_{L^2(\omega)}^2.$$ If $Q_n(s)=\sum c_j s^j$, the $j$-th term of the energy is $c_j\|\Delta^{j/2}a\|_2^2$ for even $j$ and $c_j\|\nabla\Delta^{(j-1)/2}a\|_2^2$ for odd $j$. Here $\Delta$ and $\nabla$ are the spherical Laplacian and gradient; the derivatives may be weak.



**Theorem 1**. *Let $a=A_K/\kappa_{n-1}$ and, for $T\in\mathrm{SL}(n,\mathbb R)$, let $$a_T(u)=\frac{a(T^{\mathsf T}u/|T^{\mathsf T}u|)}
 {|T^{\mathsf T}u|}.$$ Define $C=\int_{S^{n-1}}a(u)^{n+2}uu^{\mathsf T}\,d\omega(u)$ and $T_0=C^{1/2}/(\det C)^{1/(2n)}$. Then $$\label{eq:main}
 |K|_n
 \leq\kappa_n\!\left[\min_{T\in\mathrm{SL}(n,\mathbb R)}
     \mathcal E_n(a_T)\right]^{n/(2(n-1))}
 \leq\kappa_n\!\left[\mathcal E_n(a_{T_0})\right]^{n/(2(n-1))}.$$ The minimum exists, and equality of the volume with either upper bound holds exactly for ellipsoids.*



For example, the last expression in <a href="#eq:main" data-reference-type="eqref" data-reference="eq:main">[eq:main]</a> is $\frac{4\pi}{3}\big(\int(a_{T_0}^2+
\frac12|\nabla a_{T_0}|^2)\,d\omega\big)^{3/4}$ when $n=3$. Both upper bounds use only the section data. The equality class is affine even though the derivatives are taken on a Euclidean sphere.

# Proof

#### Volume at a fixed affine position.

For a symmetric convex body $L$ write $\rho_L$ for its radial function and $f=\rho_L^{\,n-1}$. Polar coordinates in $u^\perp$ give $A_L/\kappa_{n-1}=F_nf$, where $F_n$ is the normalized equatorial average (the Funk transform). The Funk–Hecke formula makes $F_n$ diagonal on spherical harmonics: its multiplier on degree $2k$ is $$\label{eq:mult}
 r_{n,2k}=(-1)^k\frac{(1/2)_k}{((n-1)/2)_k},$$ and the odd multipliers vanish. Here $(b)_k=b(b+1)\cdots(b+k-1)$ and $(b)_0=1$. Indeed, with $\nu=(n-2)/2$ the even eigenvalue is $C_{2k}^\nu(0)/C_{2k}^\nu(1)$; the generating function of the Gegenbauer polynomials gives the numerator $(-1)^k(\nu)_k/k!$, and the denominator $(2\nu)_{2k}/(2k)!$. The duplication identities give <a href="#eq:mult" data-reference-type="eqref" data-reference="eq:mult">[eq:mult]</a>.

We claim $Q_n(2k(2k+n-2))\geq |r_{n,2k}|^{-2}$. If $n=2m$, the reciprocal multiplier in absolute value is $\prod_{j=0}^{m-2}(2k+2j+1)/(2j+1)$. Pairing the factors in the two identical products for its square, using $(l+a)(l+n-2-a)=l(l+n-2)+a(n-2-a)$, gives equality. If $n\ge5$ is odd, the reciprocal multiplier is no greater than that for ambient dimension $n+1$, by the rising factorial. For $l\ge0$, $l(l+n-1)\leq (n-1)l(l+n-2)/(n-2)$; monotonicity of $P_{n+1}$ on nonnegative arguments proves the claim. If $n=3$, put $G_k=|r_{3,2k}|^{-2}$. Then $G_1=4$ and $G_{k+1}/G_k=((k+1)/(k+1/2))^2\leq(k+1)/k$ for $k\geq1$. Thus $G_k\leq4k\leq1+2k^2+k$ for $k\geq1$; $k=0$ gives equality.

By Parseval, $\mathcal E_n(A_L/\kappa_{n-1})\geq\|f\|_2^2$. The volume formula and the strict power-mean inequality give $$\label{eq:holder}
 |L|_n/\kappa_n=\int f^{n/(n-1)}\,d\omega
 \leq\|f\|_2^{\,n/(n-1)}
 \leq\mathcal E_n(A_L/\kappa_{n-1})^{n/(2(n-1))}.$$ The first inequality is strict unless $f$ is constant; a ball does give equality throughout. The energy is finite: the radial function is Lipschitz, since it is the reciprocal of the positive support function of the polar body. Thus $f$ is in $H^1$. Formula <a href="#eq:mult" data-reference-type="eqref" data-reference="eq:mult">[eq:mult]</a> gives $|r_{n,l}|^{-2}\asymp (1+l)^{n-2}$ on even degrees, so that $Q_n(l(l+n-2))|r_{n,l}|^2=O(1+l)$. This also justifies the weak derivative interpretation for every convex body in the statement.

#### Affine position and sharpness.

The $(n-1)$-Jacobian of $T$ on the plane normal to a unit vector $v$ is $|\det T|\,|T^{-\mathsf T}v|$, as follows by extending an orthonormal basis of the plane by $v$. The preimage of $u^\perp$ has unit normal $v=T^{\mathsf T}u/|T^{\mathsf T}u|$. Consequently $a_T=A_{TK}/\kappa_{n-1}$, and <a href="#eq:holder" data-reference-type="eqref" data-reference="eq:holder">[eq:holder]</a> applies at every $T$.

To see why the infimum is attained, take $r>0$ with $rB^n\subset K$. Polar coordinates give $$\|\rho_{TK}^{\,n-1}\|_2^2
  =\frac{2n-2}{n\kappa_n}\int_{TK}|x|^{n-2}\,dx
  \geq c(n,r)\|T\|_{\mathrm{op}}^{\,n-2}.$$ For the last inequality restrict to $T(rB^n)$, change variables, and use $|Tx|\geq\|T\|_{\mathrm{op}}|x\cdot v|$ for a top right singular vector $v$. The constant is positive by rotation invariance. The energy bounds the left-hand side. On $\mathrm{SL}(n,\mathbb R)$ the map $T\mapsto a_T$ is continuous in the uniform norm, and each summand of the energy is continuous and nonnegative, so the energy is lower semicontinuous. Its sublevels are closed and bounded, and therefore compact. Equality of the volume with the minimized bound implies that the minimizing $TK$ is a ball. Conversely an origin-centered ellipsoid can be sent to a ball by a determinant-one map.

For the explicit position, let $I(a)$ be the star body with radial function $a$. The section transformation gives $I(a_T)=T^{-\mathsf T}I(a)$. By polar integration its second moment matrix is $n\kappa_n C/(n+2)$, so the corresponding matrix $C$ for $a_T$ is $T^{-\mathsf T}CT^{-1}$. For $T=T_0$ this matrix is $(\det C)^{1/n}\mathrm{Id}$. If $K$ is an ellipsoid, then $I(a)$ is an ellipsoid by the section transformation applied to a ball (with a scalar volume factor if the map is not volume preserving). A centered ellipsoid with scalar second moment matrix is a ball, since the moment matrix of $MB^n$ is a positive scalar times $MM^{\mathsf T}$. Thus $a_{T_0}$ is constant, and <a href="#eq:mult" data-reference-type="eqref" data-reference="eq:mult">[eq:mult]</a> implies $\rho_{T_0K}^{\,n-1}$ is constant as well. This gives equality in the last upper bound. In the other direction equality forces $T_0K$ to be a ball by <a href="#eq:holder" data-reference-type="eqref" data-reference="eq:holder">[eq:holder]</a>.

# Derivative order and prior work

The order $d=\lceil(n-2)/2\rceil$ cannot be lowered within bounds of this normalized polynomial-quadratic form. In fact, replace $Q_n$ by a polynomial $Q$ with $Q(0)=1$ and test a fixed nonzero even spherical harmonic $Y_l$ of positive degree $l$ using $f=1+\varepsilon Y_l$. For each $l$, sufficiently small $\varepsilon$ gives a smooth symmetric convex body with this $f$: its polar support function is $f^{-1/(n-1)}$, arbitrarily close to $1$ in $C^2$, so its spherical Hessian plus itself times the identity is positive. Put $p=n/(n-1)$. At second order in $\varepsilon$, $\int f^p\,d\omega=1+\frac12p(p-1)\varepsilon^2\|Y_l\|_2^2
+O(\varepsilon^3)$, whereas the bound using $T=\mathrm{Id}$ has second-order coefficient $\frac12p Q(l(l+n-2))|r_{n,l}|^2\|Y_l\|_2^2$. A bound using a minimum over $T$ also implies the estimate at the identity. Thus $Q(l(l+n-2))|r_{n,l}|^2\geq p-1$. The multiplier asymptotic forces $\deg Q\geq d$. This is not an optimality claim over nonlinear section estimates.

The even-dimensional differential operator in this argument is the normalized inverse-square Funk operator in Rubin (Rubin 2022, Theorem 2.6(i)); the Sobolev mapping for the transform goes back to Strichartz (Strichartz 1981, Lemma 4.3). The bound uses these classical spectral ideas to estimate volume directly, with no reconstruction on its right-hand side. The usual Busemann–Petty problem is the comparison in their Problem 1, for two bodies. The analytic solution to that problem (Gardner, Koldobsky, and Schlumprecht 1999) uses derivatives of *parallel offset* sections, rather than derivatives of the central section volume as the normal varies. Gardner discusses projection and section volume estimates in (Gardner 2006, chap. 9); Martini, Mustafaev, and Zarbaliev (Martini, Mustafaev, and Zarbaliev 2025) consider other questions from the list and note that only Problem 1 had been fully resolved at the time of their account.

# AI Usage

OpenAI Dot developed the section-energy proof, the polynomial bound in odd dimensions, and the affine normalization and equality arguments. The proof does not rely on computer experiments or formal verification.

# AI Reviewers

An independent OpenAI reviewer checked the original question, the multiplier comparison, regularity, compactness and equality, and supplied the explicit section-data normalization. The reviewer also checked the derivative-order obstruction and searched for matching prior work.





Busemann, Herbert, and Clinton Myers Petty. 1956. “Problems on Convex Bodies.” *Mathematica Scandinavica* 4: 88–94. <https://doi.org/10.7146/math.scand.a-10457>.





Gardner, Richard J. 2006. *Geometric Tomography*. 2nd ed. Cambridge University Press. <https://doi.org/10.1017/CBO9781107341029>.





Gardner, Richard J., Alexander Koldobsky, and Thomas Schlumprecht. 1999. “An Analytic Solution to the Busemann–Petty Problem on Sections of Convex Bodies.” *Annals of Mathematics* 149 (2): 691–703. <https://doi.org/10.2307/120978>.





Martini, Horst, Zokhrab Mustafaev, and Sakhavet M. Zarbaliev. 2025. “Some New Minimax Inequalities for Centered Convex Bodies.” *Aequationes Mathematicae* 99: 1143–52. <https://doi.org/10.1007/s00010-024-01109-6>.





Rubin, Boris. 2022. “The Fourier Transform Approach to Inversion of $\lambda$-Cosine and Funk Transforms on the Unit Sphere.” *Proceedings of the American Mathematical Society* 150 (5): 2037–47. <https://doi.org/10.1090/proc/15948>.





Strichartz, Robert S. 1981. “$L^p$ Estimates for Radon Transforms in Euclidean and Non-Euclidean Spaces.” *Duke Mathematical Journal* 48 (4): 699–727. <https://doi.org/10.1215/S0012-7094-81-04839-0>.




