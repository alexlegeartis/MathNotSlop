# Affine Sobolev energies versus gradient determinants (2019)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

## Abstract

We give explicit constants for Haddad's (2019) determinant-gradient comparison for every finite $p\ge1$. Existence of a positive coefficient already follows from Gordon and Junge (1997). Lewis position yields the sharp coefficient for $p\ge2$ and an equality criterion; a compact Lipschitz tent and smooth approximations establish sharpness for scalar functions. The endpoint $p=1$ is classical; the bound for $1<p<2$ is not asserted sharp.

After deriving the $p=1$ case by the Blaschke–Santaló inequality, Haddad [4] asks whether the determinant-gradient comparison extends to $p>1$.

Problem 2 asks for a positive constant $c_{n,p}$ such that 

$$
\begin{aligned}
&\left(\int_{S^{n-1}}\left(\int_{\mathbb R^n}|\langle \nabla f(x),\xi\rangle|^p\,dx\right)^{-n/p}d\xi\right)^{-1/n}\\
&\quad\ge c_{n,p}\left(\int_{(\mathbb R^n)^n}|\det(\nabla f(x_1),\ldots,\nabla f(x_n))|^p\,dx_1\cdots dx_n\right)^{1/(np)}.
\end{aligned}
$$

[Haddad, §5, Problem 2, p. 18 (2019)](https://arxiv.org/pdf/1904.10427v1#page=18); [journal p. 27 (2021)](https://idus.us.es/server/api/core/bitstreams/0b3b5e91-b554-4269-ae73-9d6f8c014465/content#page=27) [4] (equivalent notation).

The surrounding discussion has $1\le p<n$, but the comparison makes sense for all finite $p\ge1$. Problem 1 is not addressed.

**Theorem 1.** Let $n\ge2$, $1\le p<\infty$ and $0\ne f\in W^{1,p}(\mathbb R^n)$. Put 

$$
v_{n,p}=\frac{2^n\Gamma(1+1/p)^n}{\Gamma(1+n/p)},\qquad \kappa_n=v_{n,2}.
$$

 With ordinary spherical surface measure the comparison holds with 

$$
c_{n,p}=\begin{cases}
[n\kappa_n^2 n!/2^n]^{-1/n}, &p=1,\\
[n v_{n,p}\sqrt{n!}\,n^{n(1/p-1/2)}]^{-1/n}, &1<p<2,\\
[n v_{n,p}(n!)^{1/p}]^{-1/n}, &p\ge2.
\end{cases}
$$

 The coefficient is sharp for $p=1$ (known) and for $p\ge2$, even among smooth compactly supported functions. For $p=2$ equality holds for all admissible $f$. For $p>2$ equality is equivalent, in Lewis position, to the representing direction measure being concentrated on the axes of some orthonormal basis, with each unoriented axis having mass one. No sharp coefficient is asserted for $1<p<2$.

*Proof.* The useful invariant is a product of the volume of a norm ball and a determinant moment. For $p>1$ its two factors can be bounded simultaneously after putting the gradient in Lewis position; the classical endpoint is recalled at the end.

Let $g=\nabla f$ be the weak gradient, with $f$ nonzero as an almost-everywhere equivalence class. Set (with integration over $\mathbb R^n$ or its $n$-fold product)

$$
\begin{aligned}
Q_g(a)&=\int|a\cdot g(x)|^p\,dx,\qquad K_g=\{a:Q_g(a)\le1\},\\
D_g&=\int |\det(g(x_1),\ldots,g(x_n))|^p\,dx_1\cdots dx_n.
\end{aligned}
$$

For every $a\ne0$, $Q_g(a)>0$. Otherwise the directional weak derivative along $a$ is zero almost everywhere. Rotate coordinates to make this a coordinate direction and use the absolute continuity on lines characterization of Sobolev functions [8, Theorem 2.36 and Remark 2.37, p. 55]. On almost every line parallel to $a$, the function is constant. By Fubini and $f\in L^p$ with finite $p$, the constant is zero on almost every such line, contradicting nonzero $f$. By Minkowski's inequality $Q_g^{1/p}$ is a norm, so its unit ball is a convex body of finite positive volume. Each directional integral is finite by $|a\cdot g|\le |a||g|$ and the determinant integral is finite by Hadamard's inequality and Fubini, since $g\in L^p$. Polar integration gives

$$
\int_{S^{n-1}}Q_g(\xi)^{-n/p}\,d\xi=n|K_g|.\tag{1}
$$

Indeed the radial function of $K_g$ is $Q_g^{-1/p}$. Here $d\xi$ is unnormalized spherical surface measure, equal to $n$ times the pushforward of Lebesgue measure on the Euclidean unit ball by radial projection. Ball's proof of Lemma 7 [1, Lemma 7, arXiv p. 10] uses the equivalent normalized-spherical convention with factor $n\kappa_n$.

The coordinates of $g$ are linearly independent in $L^p$ by the directional positivity above. Gordon and Junge [3, Theorem 0.2, p. 9] already bound the quantity $|K_g|^{1/n}D_g^{1/(np)}$ from above by a finite constant $C_{n,p}$ for such arbitrary $L^p$ coordinate functions (and also give a lower estimate). Equation (1) thus proves the existence sought by Haddad, with coefficient $n^{-1/n}/C_{n,p}$. We now derive the stated explicit constants and sharpness by a direct argument.

For any nonsingular linear map $A$, put $g_A(x)=Ag(x)$. Then $Q_{g_A}(a)=Q_g(A^Ta)$, so $K_{g_A}=A^{-T}K_g$; multilinearity of the determinant gives $D_{g_A}=|\det A|^pD_g$. Consequently

$$
|K_{g_A}|D_{g_A}^{1/p}=|K_g|D_g^{1/p}.\tag{2}
$$

We can choose $A$ to normalize the actual gradient, not merely an unrelated representation of the norm. The coordinate functions of $g$ form a basis of an $n$-dimensional subspace of $L^p$, by the nondegeneracy just proved. Lewis's change-of-basis theorem [10], in the basis formulation of [12, Theorem 2.1, Eq. (2.1)] supplies a new basis $g_A=(h_1,\ldots,h_n)$, with $A$ invertible, such that

$$
\int |g_A(x)|^{p-2}h_i(x)h_j(x)\,dx=\delta_{ij}.\tag{3}
$$

At $g_A=0$, use the value zero for this integrand, including $p<2$. As in the gradient measure of Haddad [4, v1 Lemma 2.1] (the choice of sign is immaterial here), form a finite measure $\mu$ on $S^{n-1}$ by sending $|g_A(x)|^p dx$ through $x\mapsto g_A(x)/|g_A(x)|$ on the nonzero gradients. Homogeneity and Fubini show that

$$
\begin{aligned}
Q(a)&=\int|a\cdot u|^p\,d\mu(u)=Q_{g_A}(a),\\
D&=\int|\det(u_1,\ldots,u_n)|^p\,d\mu(u_1)\cdots d\mu(u_n)=D_{g_A}.
\end{aligned}
$$

In the determinant formula the weight in each product factor cancels the corresponding homogeneous division, so zero gradients contribute zero to both expressions. In particular $K=\{Q\le1\}=K_{g_A}$. Equation (3) gives $\int u_i u_j\,d\mu(u)=\delta_{ij}$; thus $\mu$ is isotropic and its mass is $n$, obtained by summing the diagonal identities and using $|u|^2=1$. All integrands defining $Q,D$ and the isotropic moment are even in each direction. We may therefore replace $\mu$ by the average of it and its antipodal image without changing these quantities.

Ball's volume inequality in the general even isotropic measure form [11, Theorem 1], extending Ball [1, Proposition 8] and the discrete equality case of Barthe [2, Corollary 3], gives

$$
|K|\le v_{n,p}.\tag{4}
$$

Here $v_{n,p}$ is the volume of the $\ell_p$ unit ball, obtained by integrating $e^{-\sum |x_i|^p}$ along its homothetic level sets and also by taking the product of the one-dimensional integrals. In [11] the body is denoted $Z_p^*(\mu)$: its radial condition is precisely $\int|a\cdot u|^p\,d\mu(u)\le1$, and the convention for the isotropic measure is equation (0.3). For $p\ne2$, equality in (4) holds if and only if the even measure is a cross measure, that is, it lies on the axes of an orthonormal basis with mass $1/2$ at each signed basis vector. Equivalently for the unsymmetrized measure, the same axes carry all the mass and each unoriented axis has mass one.

We now use the exact determinant second moment, also recorded in [11, Eq. (2.5)]:

$$
\int|\det(u_1,\ldots,u_n)|^2\,d\mu(u_1)\cdots d\mu(u_n)=n!.\tag{5}
$$

For completeness, write the determinant as $\sum_\sigma \operatorname{sgn}(\sigma)\prod_j(u_j)_{\sigma(j)}$. On squaring, apply Fubini and isotropy to each product. The term associated to $\sigma,\tau$ is the product of $\delta_{\sigma(j),\tau(j)}$ with the two signs. It vanishes unless $\sigma=\tau$, in which case it equals one. There are exactly $n!$ such terms. Hadamard's determinant inequality [9, Eq. (1)] says $|\det(u_1,\ldots,u_n)|\le\prod_j|u_j|=1$. Hence, for $p\ge2$, $D\le n!$. For $1<p<2$, Hölder's inequality with exponents $2/p$ and $2/(2-p)$ and the total product mass $n^n$ gives

$$
D^{1/p}\le\sqrt{n!}\,n^{n(1/p-1/2)}.
$$

Multiplication by (4) and use of (2) bound the original product $|K_g|D_g^{1/p}$. Since $|K_g|>0$, equation (1) gives the announced coefficients for $p>1$, without dividing by the determinant integral. For $p=2$, $Q(a)=|a|^2$, so (4) and (5) are both equalities; (2) gives equality for the original gradient.

For $p>2$, equality of the product requires equality in (4), since its other factor is at most $(n!)^{1/p}>0$. Thus the normalized even measure is a cross measure by [11, Theorem 1]. Conversely, if it is a cross measure, $|\det|$ is zero on a tuple having repeated unoriented axes and is one on a tuple occupying every axis. Consequently $D=n!$ by (5), and (4) is an equality. This proves the claimed equality criterion in Lewis position. The general volume equality criterion and the second moment identity are classical; the next step realizes their common extremal by scalar gradients.

*Attainment by actual gradients and smooth sharpness.* A measure attaining the upper bound is not by itself a sharpness example for Sobolev functions, since it must arise from a scalar gradient. Consider the compact Lipschitz tent

$$
f_0(x)=(1-\|x\|_\infty)_+.
$$

For each coordinate $i$, let $C_i$ be the open set on which $0<|x_i|<1$ and $|x_j|<|x_i|$ for all $j\ne i$. On $C_i$, $f_0=1-|x_i|$, so its gradient is $-\operatorname{sgn}(x_i)e_i$. Off the closed unit cube the gradient is zero. Except for finitely many hyperplanes (the boundary, ties $x_i=\pm x_j$, and coordinate zero sets), these regions cover the space. The Lipschitz-to-Sobolev theorem [8, Theorems 2.36 and 3.31] identifies this almost-everywhere classical gradient with the weak gradient. The tent is not zero, being continuous and equal to one at the origin.

Each open $C_i$ has the same positive finite volume $m$: positivity follows since it contains $e_i/2$, boundedness from the unit cube, and equality of volumes from coordinate permutations preserving Lebesgue measure. Multiply the gradient by $m^{-1/p}$. Its representing direction measure now has mass one on each unoriented coordinate axis; it is isotropic, and its evenization is the basic cross measure. Equation (2) makes this normalization harmless. Thus the original tent attains the claimed coefficient for $p>2$.

To pass from this tent to smooth compactly supported functions, use nonnegative smooth convolution kernels of integral one supported in balls of radii tending to zero and at most one. For the mollifications $f_k$ of $f_0$, their gradients $g_k$ are the convolution of the weak gradient $g_0$ with the same kernels [8, Lemma 1.18, Theorem 1.19, pp. 14–18]. In particular $f_k$ are eventually nonzero (they converge locally uniformly to $f_0$), all $g_k$ have sup norm at most one, are supported in the fixed cube $[-2,2]^n$, and converge almost everywhere to $g_0$. The norm difference

$$
E_k=\int_{\mathbb R^n}\|g_k(x)-g_0(x)\|_\infty\,dx
$$

converges to zero by dominated convergence, using the bound $2\mathbf1_{[-2,2]^n}$.

For unit $a$, $|a_i|\le1$, so $|a\cdot g_k|,|a\cdot g_0|\le n$. The power function $t\mapsto t^p$ is $pn^{p-1}$-Lipschitz on $[0,n]$. Using also $||s|-|t||\le|s-t|$ and $|a\cdot v|\le n\|v\|_\infty$, we get the uniform bound

$$
|Q_{g_k}(a)-Q_{g_0}(a)|\le pn^p E_k.\tag{6}
$$

There is a positive lower bound for the tent's directional integral on the sphere. Indeed it is at least $m|a_i|^p$ for every $i$ by integrating on $C_i$. For an index maximizing $|a_i|$, note that $1=\sum_j|a_j|^2\le n|a_i|$ since all coordinates have absolute value at most one. Hence $Q_{g_0}(a)\ge m n^{-p}>0$. By (6), the approximating directional integrals are bounded below by $m n^{-p}/2$ uniformly on the sphere for sufficiently large $k$. We may now apply dominated convergence to the negative powers in the left-hand side of the original comparison; the positive lower bound is the reason for the uniform estimate (6).

The determinant integrands also converge almost everywhere on the $n$-fold product space. Hadamard's inequality bounds them by $(\sqrt n)^{np}$ on the product of the fixed support cube, while they vanish whenever a product coordinate lies outside that cube. Dominated convergence therefore gives $D_{g_k}\to D_{g_0}$. The limiting determinant integral and spherical integral are positive (by the cross measure construction and the norm-ball identity); the original ratio thus converges to the equality value for the tent. This rules out every larger constant even among smooth compactly supported functions. The same tent and smooth approximation also work for $p=2$, where $D_{g_0}>0$ and equality holds for all admissible $f$.

*The classical endpoint.* The $p=1$ inequality is already in Haddad [4, Eq. (28), v1 p. 18 and journal p. 26; v6 Eq. (25)]. In that formula the spherical integral has a prefactor $1/n$ and the directional integral an additional factor $1/2$. Converting both factors to the present convention yields exactly $c_{n,1}=(n\kappa_n^2n!/2^n)^{-1/n}$.

To see classical sharpness, use the original gradient direction measure, before any Lewis transform. For this $p=1$ direction measure $\mu$, $Q(a)=\int|a\cdot u|d\mu(u)$ is the support function of the symmetric zonoid $Z=\int[-u,u]d\mu(u)$, and $K=Z^\circ$. The zonotope volume formula [13, Eqs. (10.69), (5.82)], also recalled in [4, v1 p. 1], yields $|Z|=2^nD/n!$. The Blaschke–Santaló inequality gives $|Z||Z^\circ|\le\kappa_n^2$ with equality for ellipsoids [13, Eq. (10.28)]. Choose a nonzero smooth compactly supported radial function, for example $x\mapsto\chi(1-|x|^2)$ with a smooth transition $\chi$ equal to zero on $(-\infty,0]$ and to one on $[1,\infty)$. Its weak gradient agrees with its ordinary gradient by integration by parts [8, Chapter 1, Remark 1.24]. Orthogonal invariance of the directional integral makes $Z$ a ball, so $K$ is a reciprocal-radius ball. Their volume product is $\kappa_n^2$, giving equality. This is the known endpoint. ∎

## Related work

The positive-coefficient assertion is an application of Gordon and Junge's earlier theorem, which treats arbitrary linearly independent coordinate functions in $L^p$, not only gradients. Haddad himself discusses their Theorem 0.2 and its nonsharp comparison in the introduction [4, journal p. 4]; the argument after (1) spells out the implication for Problem 2. Our direct proof uses the classical norm normalization of Lewis, the upper-volume bound of Ball and its full measure equality characterization by Lutwak, Yang and Zhang, together with the determinant moment also recorded by the latter. The refinement here is the stated exact coefficient and sharpness by genuine scalar gradients for $p\ge2$, and the explicit bound for $1<p<2$; we make no claim to a first positive answer to Problem 2. The sharp affine functional inequalities of Haddad, Jiménez and Montenegro [5], the functional centroid inequality [7], and the higher-order affine Sobolev inequality of Haddad et al. [6] involve other comparisons, in particular bounds of function norms by affine energies.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/e5f89bafc5cd46e9584c10581bf2cd29373c97ca/results/convex-geometry-and-geometric-probability/haddad-affine-sobolev-gradient-determinant/lean) verifies the displayed comparison and integrability of its actual gradient and sphere integrals, the $p=2$ equality, the normalized equality criterion and the sharpness constructions including ordinary smooth compactly supported functions. It uses Borel representatives of $f$ and $g$ with the distributional weak-derivative identity, the Euclidean radius and actual determinant, and ordinary surface measure defined by radial projection. The verification is relative to explicit classical inputs: Hadamard's inequality; Lewis's basis theorem; the isotropic volume bound and equality case (with antipodal symmetrization); the $\ell_p$ ball volume and polar formula; the Sobolev absolute-continuity-on-lines characterization; Haddad's known $p=1$ inequality; the Lipschitz Sobolev theorem; standard mollification; the smooth weak derivative; and the classical radial zonoid volume product at $p=1$. The argument uses Gordon–Junge only for historical comparison, not as a premise of the checked direct proof. A separate existing Lean proof of the classical Hadamard bound appears in [PaperLib's column-norm theorem](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Analysis/FredholmDeterminant/FiniteMinorSeries.lean#L36-L38); it is not imported in this development. All twenty modules were independently replayed and the final declarations depend only on standard Lean axioms after the listed inputs are made explicit. The classical input theorems themselves are not checked in this package.

## AI Usage

OpenAI Dot developed the direct argument and the formalization. The matched proof now invokes the known general volume and equality theorem directly and verifies smooth sharpness via fixed compact supports, uniform directional estimates and dominated convergence.

## AI Reviewers

Separate AI reviewers checked the source question, the mathematical scope and constants, classical input applications and sharpness, and independently replayed the twenty Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/haddad-affine-sobolev-gradient-determinant/note.pdf) gave the same explicit coefficients and sharpness claims. The revision credits the earlier general volume formula of Gordon and Junge, replaces the normalization and measure-approximation steps by the exact published theorems, and uses the matched formalized smoothing argument. There is no change in mathematical scope.

## References

[1] Keith Ball. Volume ratios and a reverse isoperimetric inequality. *Journal of the London Mathematical Society*, s2-44(2):351–359, 1991. [doi:10.1112/jlms/s2-44.2.351](https://doi.org/10.1112/jlms/s2-44.2.351), [arXiv:math/9201205v1](https://arxiv.org/abs/math/9201205v1).

[2] Franck Barthe. On a reverse form of the Brascamp–Lieb inequality. *Inventiones Mathematicae*, 134(2):335–361, 1998. [doi:10.1007/s002220050267](https://doi.org/10.1007/s002220050267), [arXiv:math/9705210v1](https://arxiv.org/abs/math/9705210v1).

[3] Yehoram Gordon and Marius Junge. Volume formulas in $L_p$-spaces. *Positivity*, 1(1):7–43, 1997. [doi:10.1023/A:1009731300757](https://doi.org/10.1023/A:1009731300757).

[4] Julián Haddad. A convex body associated to the Busemann random simplex inequality and the Petty conjecture. *Journal of Functional Analysis*, 281(7):109118, 2021. [doi:10.1016/j.jfa.2021.109118](https://doi.org/10.1016/j.jfa.2021.109118), [arXiv:1904.10427v1](https://arxiv.org/abs/1904.10427v1).

[5] Julián Haddad, C. H. Jiménez, and M. Montenegro. Sharp affine Sobolev type inequalities via the $L_p$ Busemann–Petty centroid inequality. *Journal of Functional Analysis*, 271(2):454–473, 2016. [doi:10.1016/j.jfa.2016.03.017](https://doi.org/10.1016/j.jfa.2016.03.017).

[6] Julián Haddad, Dylan Langharst, Eli Putterman, Michael Roysdon, and Deping Ye. Higher-order $L_p$ isoperimetric and Sobolev inequalities. *Journal of Functional Analysis*, 288:110722, 2025. [doi:10.1016/j.jfa.2024.110722](https://doi.org/10.1016/j.jfa.2024.110722).

[7] Julián E. Haddad, Carlos Hugo Jiménez, and Letícia A. da Silva. An $L_p$-functional Busemann–Petty centroid inequality. *International Mathematics Research Notices*, 2021(10):7947–7965, 2021. [doi:10.1093/imrn/rnz392](https://doi.org/10.1093/imrn/rnz392).

[8] Juha Kinnunen. [Sobolev spaces](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf). Lecture notes, Aalto University, 2026.

[9] Kenneth Lange. Hadamard’s determinant inequality. *American Mathematical Monthly*, 121(3):258–259, 2014. [doi:10.4169/amer.math.monthly.121.03.258](https://doi.org/10.4169/amer.math.monthly.121.03.258).

[10] D. R. Lewis. Finite dimensional subspaces of $L_p$. *Studia Mathematica*, 63(2):207–212, 1978. [doi:10.4064/sm-63-2-207-212](https://doi.org/10.4064/sm-63-2-207-212).

[11] Erwin Lutwak, Deane Yang, and Gaoyong Zhang. Volume inequalities for subspaces of $L_p$. *Journal of Differential Geometry*, 68(1):159–184, 2004. [doi:10.4310/jdg/1102536713](https://doi.org/10.4310/jdg/1102536713).

[12] Gideon Schechtman and Artem Zvavitch. Embedding subspaces of $L_p$ into $\ell_p^N$, $0<p<1$. *Mathematische Nachrichten*, 227:133–142, 2001. [DOI](https://doi.org/10.1002/1522-2616%28200107%29227%3A1%3C133%3A%3AAID-MANA133%3E3.0.CO%3B2-8).

[13] Rolf Schneider. *Convex bodies: the Brunn–Minkowski theory*, volume 151 of Encyclopedia of Mathematics and its Applications. Cambridge University Press, 2nd expanded edition, 2014. [doi:10.1017/CBO9781139003858](https://doi.org/10.1017/CBO9781139003858).
