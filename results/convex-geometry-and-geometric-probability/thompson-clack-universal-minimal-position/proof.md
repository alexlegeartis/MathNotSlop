# Abstract
Thompson asked when Clack's necessary condition for minimal Minkowski surface area among equal-volume affine positions is sufficient. We characterize universal sufficiency in either variable: for a fixed strictly convex isoperimetrix it holds for every convex body exactly when the isoperimetrix is an ellipsoid; for a fixed affine class of convex bodies it holds for every smooth symmetric anisotropy exactly when the projection body is an ellipsoid. The latter remains true when the anisotropies are restricted to either the Busemann or the Holmes–Thompson definition of area. The counterexamples use John's contact measures and a perturbation of the Euclidean surface-area functional, respectively.

# Question and result
Thompson's Problem 5.5.2 contains a separate question about uniqueness of minimal positions, followed by the question considered here ([Thompson (1996)](https://doi.org/10.1017/CBO9781107325845.012), p. 309):

> “Under what conditions on $K$ or on $B$ is the criterion in Theorem 5.5.13 sufficient to guarantee that the position is minimal?”
> — A. C. Thompson, [*Minkowski Geometry*](https://doi.org/10.1017/CBO9781107325845.012), 1996, p. 309, Problem 5.5.2 (second question)

Theorem 5.5.13, Eq. (5.34), assumes that the isoperimetrix $I_B$ is strictly convex. We answer the two natural universal versions of this question, with a condition on either variable alone. We do not classify individually admissible pairs or address the separate uniqueness question.

Let $d\geq2$. For a full-dimensional convex body $K\subset\mathbb R^d$, denote its Euclidean surface area measure by $S_K$, and for a strictly convex origin-symmetric body $I$ put $\sigma=h_I$. The function $\sigma$ is positive away from zero, even, convex, positively homogeneous of degree one, and differentiable away from zero. The anisotropic area and Clack tensor are
$$
 {\cal A}_\sigma(K)=\int\sigma(u)\,dS_K(u),\qquad
 C_\sigma(K)=\int\nabla\sigma(u)\otimes u\,dS_K(u).
$$
Clack's condition is $C_\sigma(K)=({\cal A}_\sigma(K)/d)\operatorname{Id}$. Minimality means that no $T\in\mathrm{SL}(d)$ lowers the area of $K$.

**Theorem.**

1. Fix $\sigma=h_I$ as above. Clack's condition implies minimality for every full-dimensional convex body $K$ if and only if $I$ is an ellipsoid. Otherwise there is a centrally symmetric polytope satisfying the condition but not minimizing area.
1. Fix the affine class of a full-dimensional convex body $K$. In every equal-volume position, Clack's condition implies minimality for every smooth strictly convex origin-symmetric isoperimetrix if and only if the projection body $\Pi K$ is an ellipsoid. Sufficiency holds for every $\sigma$ as above. Necessity remains true when testing only isoperimetrices of smooth positively curved symmetric unit balls under either standard definition, Busemann or Holmes–Thompson.

For either of these standard area definitions, in part (1), among unit balls with strictly convex isoperimetrix, the ellipsoid condition on $I_B$ is equivalent to $B$ being an ellipsoid.

# Preparations
All sphere integrals below are with respect to the indicated finite measure. The cofactor formula gives
$$
 {\cal A}_\sigma(TK)=\int\sigma(T^{-t}u)\,dS_K(u),\qquad T\in\mathrm{SL}(d).
$$
Indeed the normal transforms into $T^{-t}u/|T^{-t}u|$ and the area factor is $|T^{-t}u|$. Homogeneity cancels the denominator. This formula, first proved facetwise for polytopes, extends by weak continuity of surface area measure.

Put $\mu=S_K$, $F(A)=\int\sigma(Au)\,d\mu(u)$. This is convex in the unrestricted matrix variable and differentiable near invertible matrices. At identity,
$$
 DF(\operatorname{Id})[H]=\operatorname{tr}(H C_\sigma(K)^t).
$$
The tangent space to $\mathrm{SL}(d)$ consists of trace-free matrices there. Euler's identity gives $\operatorname{tr}C_\sigma(K)={\cal A}_\sigma(K)$, so stationarity is precisely Clack's condition. This agrees with Thompson's normalization $u/\sigma(u)$ of the normal and area element $\sigma(u)dS_K(u)$, since $\nabla\sigma$ is homogeneous of degree zero. Stationarity at $A_0$ is precisely the condition on $A_0^{-t}K$.

Changing coordinates and scaling the anisotropy causes no problem: if $Q\in\mathrm{SL}(d)$, $c>0$, $\widetilde\sigma(x)=c\sigma(Qx)$, and $K=Q^{-t}\widetilde K$, then
$$
 F_{\sigma,K}(A)=c^{-1}F_{\widetilde\sigma,\widetilde K}(Q^{-1}AQ).
$$
Thus both stationarity and minimality are preserved by this correspondence.

Because $\sigma$ is even, only the even part $\mu^e=(\mu+\check\mu)/2$ of the normal measure matters. Cauchy's projection formula is
$$
 h_{\Pi K}(v)=\tfrac12\int |v\cdot u|\,d\mu^e(u).
$$
The spherical cosine transform on even measures is injective, and $\Pi(TK)=|\det T|T^{-t}\Pi K$; both are standard facts (see ([Gardner (2006)](https://www.cambridge.org/core/books/geometric-tomography/FA1A47CCEF63CEBA228520A57294CF7A); [Schneider (2014)](https://doi.org/10.1017/CBO9781139003858))). Consequently $\Pi K$ is an ellipsoid exactly when some equal-volume position of $K$ has $\mu^e$ a positive multiple of uniform sphere measure. The injectivity follows from the nonzero cosine-transform eigenvalues on all even harmonic degrees and density of spherical polynomials. Analogously, the Funk transform on even functions has nonzero eigenvalues on every even harmonic degree; for $d=2$ it averages the two perpendicular antipodal points. We use both facts below.

# A condition on the isoperimetrix
If $I$ is an ellipsoid, change coordinates and scale so that $\sigma=|\cdot|$. Suppose the criterion holds. Write $A=UP$ in polar decomposition, with $U$ orthogonal and $P$ positive symmetric of determinant one. Convexity, stationarity at identity, and the arithmetic-geometric mean give
$$
 F(A)=F(P)\ge F(\operatorname{Id})+
 \frac{F(\operatorname{Id})}{d}(\operatorname{tr}P-d)
 \ge F(\operatorname{Id}).
$$
This is the classical Euclidean Petty criterion ([Petty (1961)](https://doi.org/10.2307/2034885)).

Conversely, let $D=\{\sigma\leq1\}=I^\circ$ be nonellipsoidal. Write its maximum-volume inscribed ellipsoid as $L B_2^d$ with $L$ positive symmetric. Set $c=(\det L)^{1/d}$ and $Q=L/c$; the coordinate change just described replaces $\sigma$ by $\sigma(L\,\cdot)$. We may therefore assume that the John ellipsoid of $D$ is the Euclidean ball. Then $\sigma(x)\le |x|$ and $\sigma(v)<1$ for some unit $v$.

John's contact theorem (John (1948)) gives unit contact vectors $u_i$ and positive $a_i$ with $\sum_i a_i u_i\otimes u_i=\operatorname{Id}$, hence $\sum_i a_i=d$. At each contact, $\sigma(u_i)=1$ and $\nabla\sigma(u_i)=u_i$: the differentiable nonnegative function $|x|-\sigma(x)$ vanishes there. The even measure
$$
 \mu_0=\tfrac12\sum_i a_i(\delta_{u_i}+\delta_{-u_i})
$$
has zero vector first moment and spans all directions. Minkowski's existence and uniqueness theorems ([Schneider (2014)](https://doi.org/10.1017/CBO9781139003858)) realize it as the surface area measure of a centrally symmetric polytope $K$, after translation. Its area is $d$; the John identity and oddness of $\nabla\sigma$ give $C_\sigma(K)=\operatorname{Id}$. However a rotation $R\in\mathrm{SO}(d)$ sending one contact vector to $v$ satisfies
$$
 F(R)=\sum_i a_i\sigma(Ru_i)<\sum_i a_i=d=F(\operatorname{Id}).
$$
Every summand is bounded above by $a_i$, and one is strictly smaller. This proves part (1).

# A condition on the convex body
## Sufficiency
Suppose $\Pi K$ is an ellipsoid, and put $K$ in a position where $\mu^e$ is uniform up to scale. This time $F(A)$ is invariant under *right* multiplication by an orthogonal matrix. It suffices to show that every stationary $A_0$ is minimizing. In the left polar decomposition $A_0=P_0U_0$, $P_0$ is also stationary on $\mathrm{SL}(d)$. Thus
$$
 DF(P_0)[H]=c_0\operatorname{tr}(P_0^{-1}H),\qquad c_0=F(P_0)/d>0,
$$
because the tangent space is the kernel of this trace functional and homogeneity determines $c_0$. For every positive symmetric $P$ with determinant one,
$$
 F(P)\ge F(P_0)+c_0(\operatorname{tr}(P_0^{-1}P)-d)\ge F(P_0).
$$
The last inequality follows by applying arithmetic-geometric mean to the eigenvalues of $P_0^{-1/2}PP_0^{-1/2}$. Right orthogonal invariance completes the proof for all positions.

## Necessity
Suppose $\Pi K$ is not an ellipsoid. By Petty's theorem choose an equal-volume Euclidean-minimal position of $K$; writing $M=\mu(S^{d-1})$, its normal measure satisfies
$$
 \int u\otimes u\,d\mu(u)=\frac{M}{d}\operatorname{Id}.
$$
Its even part is not proportional to uniform measure. There is a real even spherical harmonic $f$ of degree $\ell\ge4$ with $\int f\,d\mu\ne0$: if all positive-degree even harmonic moments vanished, density would make the even measure uniform, and degree two already vanishes by isotropy.

The function $L(R)=\int f(Ru)\,d\mu(u)$ on $\mathrm{SO}(d)$ is nonconstant, since it is nonzero at identity but has zero Haar mean. For small real $\varepsilon$ use the anisotropy with sphere support $h_\varepsilon=1+\varepsilon f$. Its spherical support Hessian $\nabla^2_S h_\varepsilon+h_\varepsilon\operatorname{Id}$ is positive definite, so it defines a smooth positively curved symmetric isoperimetrix. The argument works also with $h_\varepsilon=1+\varepsilon f+O(\varepsilon^2)$ in a smooth family or first variation $-f$.

Use the right polar coordinates $A=R\exp H$, $R\in\mathrm{SO}(d)$, $H$ symmetric trace-free. They form a smooth bijection to $\mathrm{SL}(d)$ with smooth inverse. Define
$$
 \Psi(\varepsilon,R,H)=\int\sigma_\varepsilon(R\exp(H)u)\,d\mu(u).
$$
This function is smooth near $\varepsilon=0,H=0$ with $R$ arbitrary; parameter derivatives pass under the finite integral because the arguments remain in compact regions away from zero. At $\varepsilon=0$ it is independent of $R$, and isotropy gives $D_H\Psi(0,R,0)=0$. For symmetric trace-free $J$, differentiation yields
$$
 D_H^2\Psi(0,R,0)[J,J]=
 \int \left(2u^tJ^2u-(u^tJu)^2\right)\,d\mu(u)
 \ge \frac Md\operatorname{tr}J^2.
$$
Here Cauchy's inequality bounds $(u^tJu)^2\le u^tJ^2u$, and isotropy gives the last integral. The Hessian is positive definite.

The implicit function theorem supplies a smooth branch $H_\varepsilon(R)$ with $D_H\Psi(\varepsilon,R,H_\varepsilon(R))=0$ and $H_\varepsilon(R)=O(\varepsilon)$ uniformly. Indeed the positive Hessian at zero is independent of $R$, and remains positive definite on a common small $H$-ball and $\varepsilon$-interval by compactness of $\mathrm{SO}(d)$. Local implicit branches exist and agree where they overlap by strict convexity in that ball; a finite subcover gives the global branch and uniform bounds. Its reduced energy has the uniform expansion
$$
 \Phi_\varepsilon(R)=\Psi(\varepsilon,R,H_\varepsilon(R))
 =M+\varepsilon L(R)+O(\varepsilon^2).
$$
The vanishing zeroth-order $H$-gradient and $H_\varepsilon=O(\varepsilon)$ justify the expansion by Taylor's theorem. For sufficiently small nonzero $\varepsilon$, two rotations with distinct $L$-values therefore have distinct reduced energies.

Choose a maximizer $R_{\max}$ of $\Phi_\varepsilon$. Its derivative in $R$ vanishes; the chain rule and the defining $H$-stationarity give full stationarity of $\Psi$ there. Thus $A_{\max}=R_{\max}\exp H_\varepsilon(R_{\max})$ is stationary for $F_{\sigma_\varepsilon}$ on $\mathrm{SL}(d)$. Yet another rotation on the same branch gives strictly lower energy. The position $A_{\max}^{-t}K$ satisfies Clack's condition but is not minimal.

## Standard Minkowski area definitions
Thompson ([Thompson (1996)](https://doi.org/10.1017/CBO9781107325845.012), §5.4) identifies the Holmes–Thompson isoperimetrix with a positive multiple of $\Pi(B^\circ)$, and the Busemann isoperimetrix with a positive multiple of the polar of the intersection body $J(B)$. Scalar factors do not affect either stationarity or minimization.

For Holmes–Thompson area choose an even smooth positive density $g_\varepsilon=a+b\varepsilon f$ on the sphere, with constants chosen so that its half cosine transform is $1+\varepsilon f$. This is possible by the nonzero degree-zero and degree-$\ell$ eigenvalues. The density has zero vector first moment. Minkowski's theorem realizes it as $S_{B^\circ}$ for a symmetric convex body $B^\circ$, smooth and positively curved by regularity for smooth strictly positive prescribed density. Equivalently, local regularity follows near a sphere by the implicit function theorem for the Minkowski support equation: the linearization $\Delta_S+(d-1)$ is invertible on even functions, and elliptic regularity gives smoothness. Thus the counterexample anisotropy is realized in this standard class.

For Busemann area use the normalized Funk transform $\mathcal R$ and its nonzero degree-$\ell$ eigenvalue $\lambda_\ell$. Choose the unit ball with radial function
$$
 \rho_B(u)^{d-1}=1+\varepsilon f(u)/\lambda_\ell.
$$
For small $\varepsilon$ it is a smooth positively curved symmetric convex body (a small $C^2$ perturbation of the sphere). Polar coordinates in $u^\perp$ yield section volume $\kappa_{d-1}(1+\varepsilon f(u))$; hence the isoperimetrix has sphere support proportional to $(1+\varepsilon f)^{-1}=1-\varepsilon f+O(\varepsilon^2)$. The same stationary construction applies with first variation $-f$.

Finally, an origin-symmetric body has ellipsoidal projection body only if it is ellipsoidal, by cosine-transform injectivity, covariance and uniqueness of the surface area measure. Likewise an origin-symmetric body has ellipsoidal intersection body only if it is ellipsoidal, by the injectivity of the Funk transform on its even radial power and covariance of the intersection body. Polarity preserves ellipsoids. This proves the equivalence in the standard definitions asserted in part (1), under the original strict-isoperimetrix hypothesis.

# Related Work
Petty ([Petty (1961)](https://doi.org/10.2307/2034885)) established the Euclidean necessary-and-sufficient criterion. Clack ([Clack (1990)](https://doi.org/10.1112/S0025579300012948)) extended necessity to Minkowski surface area and exhibited failures of the general sufficiency and uniqueness statements, as Thompson records on p. 181. Mou ([Mou (2025)](https://doi.org/10.11845/sxjz.2023039b), Theorem 1.1 and §5) restates the necessary criterion and discusses these earlier examples while extending the setting to affine total variation. Accordingly the contribution here is not the existence of counterexamples or the Euclidean sufficiency result, but the stated universal conditions on each variable. The original Clack paper's full text was inaccessible during the priority check; its author-written review and Thompson's later explicit questions corroborate the scope. The proof uses classical John and Minkowski theorems, the cosine and Funk transforms, and a finite-dimensional implicit-function argument.

# AI Usage
OpenAI Dot developed both universal characterizations and their proofs, checked the original question and the relevant prior work, and drafted this note.

# AI Reviewers
A separate OpenAI researcher independently checked the original source, both full mathematical arguments, the normalizations and area realizations, and the scoped literature search, including Mou's 2025 paper.

# References

Anthony C. Thompson (1996), *Minkowski Geometry*. Cambridge University Press, [Chapter 10](https://doi.org/10.1017/CBO9781107325845.012).

Rolf Clack (1990), “Minkowski surface area under affine transformations,” *Mathematika* 37(2), 232–238. https://doi.org/10.1112/S0025579300012948

Shuang Mou (2025), “The Minimal Affine Total Variation in Minkowski Spaces,” *Advances in Mathematics (China)* 54(1), 164–176. https://doi.org/10.11845/sxjz.2023039b

C. M. Petty (1961), “Surface area of a convex body under affine transformations,” *Proceedings of the American Mathematical Society* 12(5), 824–828. https://doi.org/10.2307/2034885

Fritz John (1948), “Extremum Problems with Inequalities as Subsidiary Conditions,” in *Studies and Essays Presented to R. Courant on His 60th Birthday*, Interscience, 187–204.

Richard J. Gardner (2006), *Geometric Tomography*, 2nd ed. [Cambridge University Press](https://www.cambridge.org/core/books/geometric-tomography/FA1A47CCEF63CEBA228520A57294CF7A).

Rolf Schneider (2014), *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed. https://doi.org/10.1017/CBO9781139003858

