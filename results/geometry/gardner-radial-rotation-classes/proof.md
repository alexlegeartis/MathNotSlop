# The question and theorem

Gardner’s Problem 3 at the 2007 AIM workshop on Fourier analytic methods in convex geometry (Gardner 2007) asks for a radial dual of the rotation-class density theorem of Schneider–Schuster (Schneider and Schuster 2007). We take the literal radial analogue: the closed class consists of nonnegative radial sums of rotations of a generator, and a generalized member has radial function equal to a difference of two members of that class. We do not identify this with every possible notion of generalized $k$-intersection body.



**Theorem 1**. *Let $B$ have a continuous strictly positive radial function on $S^{n-1}$, $n\ge2$. A dense $G_\delta$ of $A\in GL^+(n)$ have the property that the linear span of radial functions of rotations of $AB$ is uniformly dense in $C(S^{n-1})$ if $B\ne-B$, and in the even subspace if $B=-B$. In particular $A$ can be arbitrarily close to the identity. Convex targets can be approximated with convex bodies and convex positive operands. If the generator is a genuine symmetric intersection body, the even conclusion has genuine intersection-body operands.*



# The harmonic propagation argument

For real $s$ consider the action $T_A^{(s)}f(u)=|A^{-1}u|^s f(A^{-1}u/|A^{-1}u|)$. This corresponds to homogeneous extensions of degree $s$; radial functions have $s=-1$. Let $W$ be the uniform closed linear span of the $GL^+(n)$ orbit of $\rho_B$. Rotation averages project onto each real harmonic space $\mathcal H_m$, and preserve $W$. Each $\mathcal H_m$ is irreducible under $SO(n)$ (for $n=2$ use the real sine–cosine pair). Hence any nonzero harmonic projection in $W$ gives the entire harmonic space.

For a nonzero trace-free symmetric $M$, differentiate at the identity, on the restriction of a harmonic homogeneous polynomial $P$ of degree $m$. Its homogeneous extension is $|x|^{s-m}P(x)$, and on the sphere the generator is $$D_M^{(s)}P=(m-s)(x^\top Mx)P-(Mx)\cdot\nabla P.$$ The latter term has degree $m$, while the highest harmonic of the quadratic product is nonzero: otherwise $|x|^2$ would divide the product of two nonzero harmonic polynomials. The real quadratic $|x|^2$ is irreducible for $n\ge2$ and by harmonic decomposition divides neither factor. Thus for $s<0$ the coupling from degree $m$ to $m+2$ is nonzero. Differentiation on polynomial inputs is uniform and hence preserves $W$.

The substitution $u=Av/|Av|$ has surface Jacobian $\det A\,|Av|^{-n}$. Consequently $$\langle T_A^{(s)}f,g\rangle
   =\det A\,\langle f,T_{A^{-1}}^{(-n-s)}g\rangle .$$ For trace-free generators the adjoint is therefore $-(D_M^{(-n-s)})$. When $s=-1$ the dual exponent is $1-n<0$, so the same upper coupling proves a nonzero lower coupling for $s=-1$: choose $Q\in\mathcal H_{m-2}$ with $P=\pi_m D_M^{(1-n)}Q\ne0$, giving $\langle D_M^{(-1)}P,Q\rangle=-\|P\|^2$. Thus from $\mathcal H_m\subset W$ one obtains $\mathcal H_{m-2}\subset W$. The positive mean supplies degree zero and all even degrees. If the radial function is not even, some odd projection is nonzero; descending and ascending by two supplies every odd degree. For an even generator parity is preserved.

# A single nearby generator

For $Y_m\in\mathcal H_m$ represented as a homogeneous polynomial, the coefficient of $T_A^{(-1)}\rho_B$ is $$\det A\int_{S^{n-1}}\rho_B(v)Y_m(Av)|Av|^{1-n-m}\,d\sigma(v).$$ It is real analytic in $A$ on the connected group $GL^+(n)$: locally $|Av|^2$ is uniformly bounded away from zero, giving uniformly convergent analytic expansions under the integral. For each desired degree choose $Y_m$ making this coefficient not identically zero, as follows from the harmonic propagation in $W$. Each nonzero locus is open and dense; Baire’s theorem gives a dense $G_\delta$ of matrices with all desired harmonic projections nonzero. For such an $A$, rotating $\rho_{AB}$ and taking character projections supplies each harmonic space in its closed linear span. Polynomial approximation on the sphere completes the density proof. Positive targets are approximated by positive finite signed sums; split the signs to obtain a difference of members of the closed radial class.

# Convex and intersection-body operands

A convex target can first be approximated by smooth positively curved convex bodies and then by finite radial harmonic polynomials in $C^2$, preserving convexity (strict positivity of the gauge curvature is open). For any such polynomial $p$, the harmonic projection argument expresses it exactly as $$p(u)=\int_{SO(n)} a(R)\rho_{AB}(R^{-1}u)\,dR$$ with a continuous real density $a$: form each degree by a character projection, rotate and linearly combine, then sum finitely many degrees. If the mean radius is $f_0>0$, take $b>\|a\|_\infty$. The ball of radius $bf_0$ and the function $bf_0+p$ belong to the closed positive rotation class by Riemann sums; for large $b$ the latter is convex by $C^2$ closeness after rescaling to a sphere. Their radial difference is the convex approximant.

For ordinary intersection bodies, the radial function is a constant times the Funk transform of $\rho_U^{n-1}$. Each even harmonic eigenvalue is nonzero. For a finite even polynomial, invert the transform degreewise and add a sufficiently large constant to that inverse to write the polynomial as a difference of radii of two genuine intersection bodies. If the original $B$ is itself an intersection body of an origin-symmetric $U$, linear covariance preserves the class, and positive sums or positive rotation averages remain genuine intersection bodies by adding or averaging the positive input powers before applying the Funk transform. This proves the stated even one-generator version. Ordinary intersection bodies are symmetric, so no asymmetric ordinary intersection-body claim is made.

# Related work

The character projection and Baire method follow the style of the support-function proof of (Schneider and Schuster 2007); their theorem uses homogeneity $+1$. The homogeneous-action argument is an elementary instance of classical degenerate principal-series representation theory (Howe and Lee 1999). The new contribution here is the radial one-nearby-generator density application and the stated convex and even genuine-operand conclusions, rather than a new general representation theory. Targeted exact literature and Left to Solve searches found no matching radial theorem. The workshop wording is an algebraic analogy, not a fixed definition of all generalized intersection bodies.

# AI Usage

An OpenAI research agent derived the negative-degree action, harmonic argument and radial class construction. OpenAI Dot prepared the note.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the harmonic propagation, adjoint relation, analytic Baire argument, convex and even scope. No formal proof-assistant verification is claimed.





Gardner, Richard J. 2007. “Problem 3, Problems from the AIM Workshop on Fourier Analytic Methods in Convex Geometry.” <https://aimath.org/WWN/fourierconvex/fourierconvex.pdf>.





Howe, Roger, and Soo Teck Lee. 1999. “Degenerate Principal Series Representations of $GL_n(\mathbb C)$ and $GL_n(\mathbb R)$.” *Journal of Functional Analysis*, 244–309. <https://doi.org/10.1006/jfan.1999.3427>.





Schneider, Rolf, and Franz E. Schuster. 2007. “Rotation Invariant Minkowski Classes of Convex Bodies.” *Mathematika* 54: 1–13. <https://doi.org/10.1112/S0025579300000152>.




