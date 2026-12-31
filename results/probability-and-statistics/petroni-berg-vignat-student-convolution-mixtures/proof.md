# Classification of Student convolution mixtures (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

For positive real convolution powers of Student laws, [Cufaro Petroni (2007), Proposition 5.2 and Section 5.3, preprint pp. 18–20](https://arxiv.org/pdf/math/0702058v1#page=19), proved a finite mixture over odd degrees at integer times for an initial Student law with three degrees of freedom, then proposed extending the formulas to mixtures over arbitrary degrees of freedom at every time. In his notation the order parameter counts degrees of freedom.

[Berg and Vignat (2008), Conjecture 3, p. 3](https://arxiv.org/pdf/0803.3198v1#page=3), give the precise fixed-scale formulation in which the initial law has $2\nu_0$ degrees of freedom:

> Conjecture 1 extends to non-integer sampling times $c$ under the following form: for all $\nu_0>0$ and all $c>0$,

$$
 f_{\nu_0,1}^{*c}(x)=\int_{[\nu_0,\infty)}
               c^{-1}f_{\nu,1}(x/c)\,Q(d\nu).
$$

Here $Q$ is a probability measure over the order $\nu$; the integral has been written in probability-measure notation. The common linear scale is prescribed to be $c$. Berg and Vignat proved the positive integer-time odd-degree case and a noninteger-time obstruction to mixing on the odd-degrees grid, but left the arbitrary degree mixture question unresolved. We classify the prescribed-scale case, not combinations with arbitrary or random scales.

## Theorem

For integer dimension $d\ge1$ set
$$
 f_{\nu,d}(x)=\frac{\Gamma(\nu+d/2)}{\pi^{d/2}\Gamma(\nu)}
          (1+\|x\|^2)^{-\nu-d/2},\qquad \nu>0 .
$$
This spherical Student density has Bessel order $\nu$, degrees of freedom $2\nu$, and the scale convention of Berg–Vignat. Its characteristic function is $k_\nu(\|u\|)$, where
$$
 k_\nu(u)=\frac{2^{1-\nu}}{\Gamma(\nu)}u^\nu K_\nu(u),\qquad u>0,\quad k_\nu(0)=1.
$$
It is known to be infinitely divisible. For any $\nu_0,c>0$, the convolution power with characteristic function $k_{\nu_0}(\|u\|)^c$ admits a representation as a mixture of the fixed-scale $c^{-d} f_{\nu,d}(x/c)$ over an arbitrary probability measure on $(0,\infty)$ if and only if at least one of the following holds:
1. $c=1$;
2. $\nu_0=1/2$ (the Cauchy case);
3. $\nu_0=m+1/2$ for an integer $m\ge1$ and $c$ is a positive integer.

Furthermore any representing probability measure in a positive case is supported on the finite set
$$
 \{\nu_0,\nu_0+1,\ldots,M\},\qquad M=\tfrac12+c(\nu_0-\tfrac12),
$$
with both endpoints charged (if the set is a singleton this means it has probability one). The measure is uniquely determined by the large-argument characteristic function coefficients. In particular removing the source's lower-support restriction or allowing continuous degree mixing does not create further cases.

The positive cases are classical (the single law and Cauchy stability) or previously proved by Berg–Vignat. There are no other cases even with completely arbitrary degree mixing. This supplies a negative answer to the universal conjecture and its full parameter classification.

## Proof

It suffices for necessity to work in dimension one: restricting the rotationally symmetric characteristic functions to a coordinate gives exactly the same $k_\nu(|u|)$, and a proposed $d$-dimensional mixture yields the corresponding one-dimensional identity. The positive constructions at the end hold for every dimension.

Suppose that a probability measure $Q$ on $(0,\infty)$ gives such a mixture. Fourier transformation and Fubini, valid for probability mixtures, give
$$
 k_{\nu_0}(u)^c=\int_{(0,\infty)} k_\nu(cu)\,Q(d\nu),\qquad u>0 .
\tag{1}
$$
For $u>0$ each integrand is strictly positive. All fixed orders $\nu>0$ satisfy the standard large-positive-argument Bessel asymptotic ([DLMF 10.40.2](https://dlmf.nist.gov/10.40.E2))
$$
 k_\nu(u)\sim D_\nu e^{-u}u^{\nu-1/2},\qquad D_\nu=2^{1-\nu}\sqrt{\pi/2}/\Gamma(\nu)>0.
\tag{2}
$$
There are full asymptotic expansions of this expression in successive integer inverse powers of $u$. Raising the positive leading expression at fixed $\nu_0$ to $c>0$ preserves the full expansion by Taylor's theorem at 1.

### 1. Positive mixing implies finite consecutive-order grid

Set $M=1/2+c(\nu_0-1/2)$. The left side of (1), multiplied by $e^{cu}u^{1/2-M}$, tends to $D_{\nu_0}^c$. On the right each $\nu>M$, by (2), has normalized integrand tending to $+\infty$. Fatou's lemma forces $Q((M,\infty))=0$. If $M\le0$ this already makes (1) impossible.

For clarity, we justify the uniform bound needed to peel off point masses, including near $\nu=0$. For any fixed $L>0$ the standard integral representation of $K_\nu(t)$, [DLMF 10.32.9](https://dlmf.nist.gov/10.32.E9), gives, for $t\ge1$ and $0<\nu\le L$,
$$
 e^t\sqrt{t}K_\nu(t)
 =\sqrt{t}\int_0^\infty e^{-t(\cosh v-1)}\cosh(\nu v)\,dv
 \le\int_0^\infty e^{-y^2/2+Ly}\,dy<\infty .
\tag{3}
$$
Here $y=\sqrt{t}v$, $\cosh v-1\ge v^2/2$, and $\cosh(\nu v)\le e^{Lv}$. The factor $2^{1-\nu}/\Gamma(\nu)$, extended by zero at $\nu=0$, is bounded on every compact order interval $[0,L]$. Thus for $0<\nu\le L$, fixed $c>0$ and large $u$,
$$
 0\le e^{cu}u^{1/2-L}k_\nu(cu)\le C_{c,L} u^{\nu-L}\le C_{c,L}.
\tag{4}
$$
No uniform full asymptotic expansion is needed; (4) and the pointwise leading asymptotic suffice for the mixture.

Applying dominated convergence to (1), whose mixing measure is now supported on $(0,M]$, gives
$$
 Q(\{M\}) D_M c^{M-1/2}= D_{\nu_0}^c .
\tag{5}
$$
In particular the upper endpoint is an atom of positive mass.

We give the full residual induction, including when a coefficient is zero. Suppose all atoms at $M,M-1,\ldots,M-j+1$ have been removed from $Q$ (including zero masses), and the remaining nonnegative measure $Q_j$ is supported on $(0,L_j]$ with $L_j=M-j>0$. The residual $R_j(u)=\int k_\nu(cu)Q_j(d\nu)$ is the target $k_{\nu_0}(u)^c$ minus the already removed finitely many fixed-order terms. At $j=0$ the target has a full expansion
$$
 R_0(u)=e^{-cu}u^{M-1/2}\left(a_0+a_1/u+a_2/u^2+\cdots\right)
$$
in the Poincaré sense, $a_0=D_{\nu_0}^c$. The induction hypothesis on the expansion is that the coefficients before index $j$ in the expansion of the residual vanish, so
$$
 R_j(u)=e^{-cu}u^{L_j-1/2}(b_j+O(1/u)),
\tag{6}
$$
and its full expansion continues in integer inverse powers relative to this exponent. The $O(1/u)$ is justified by taking the finite expansions one term further than the displayed order.

Normalize (6) by $e^{cu}u^{1/2-L_j}$. By (4) and dominated convergence,
$$
 b_j=Q_j(\{L_j\})D_{L_j}c^{L_j-1/2}\ge0 .
$$
Thus we can remove the point mass $Q_j(\{L_j\})\delta_{L_j}$, even if it is zero, obtaining the nonnegative $Q_{j+1}$ and residual satisfying $R_{j+1}(u)=O(e^{-cu}u^{L_j-3/2})$; this again has the full expansion with the first additional coefficient cancelled. Multiplying by $e^{cu}u^{3/2-L_j}$, the normalized residual is bounded. But its integrands for every fixed $\nu>L_j-1$ diverge to $+\infty$ by (2); Fatou forces $Q_{j+1}((L_j-1,\infty))=0$. This establishes the induction with $L_{j+1}=L_j-1$. Once $L_j\le0$, no remaining measure on positive orders is possible. Hence $Q$ is a finite measure supported on the positive members of the descending arithmetic grid $M,M-1,\ldots$. Its atoms, including any zero ones, are uniquely determined in the induction.

We can now use the earlier exact **Berg–Vignat Theorem 2** for the target tail. Writing $A_\nu=\Gamma(\nu+1/2)/(\sqrt\pi\Gamma(\nu))$, this gives
$$
 f_{\nu_0,1}^{*c}(x)\sim c A_{\nu_0}|x|^{-2\nu_0-1}\qquad(|x|\to\infty).
\tag{7}
$$
Each component at scale $c$ has density $c^{-1}f_{\nu,1}(x/c)\sim c^{2\nu} A_\nu |x|^{-2\nu-1}$. Since $Q$ is now finite atomic, positive and nonempty, its smallest positively charged order $\nu_{\min}$ gives the unique slowest power tail with positive coefficient. The target tail (7) forces $\nu_{\min}=\nu_0$; there can be no cancellation. These tail comparisons are legitimate pointwise: the target has a continuous density by the integrability of its characteristic function (2), and after the finite reduction the mixture likewise is continuous. Any equality of measures is thus equality of their continuous densities. In particular no unjustified uniform tail expansion for arbitrary continuous mixing was used.

It follows that $M-\nu_0$ is a nonnegative integer, and, for $J=M-\nu_0\ge0$, the representation has the finite form
$$
 H(u):=\sum_{j=0}^J p_j k_{\nu_0+j}(cu)=k_{\nu_0}(u)^c,\qquad
 p_j\ge0,\quad\sum p_j=1,\quad p_0p_J>0 .
\tag{8}
$$
When $J=0$ the endpoint condition means $p_0=1$.

### 2. Noninteger orders other than half-integers

Assume $\nu_0\notin\tfrac12\mathbb Z$. For a noninteger positive $\nu$, the identities for $I_{\pm\nu}$ and $K_\nu$ (DLMF 10.25.2 and 10.27.2) give, locally with a chosen logarithm of $z$,
$$
 k_\nu(z)=A_\nu^*(z^2)+z^{2\nu}B_\nu^*(z^2)
\tag{9}
$$
with $A_\nu^*,B_\nu^*$ analytic at zero,
$$
 A_\nu^*(0)=1,\qquad B_\nu^*(0)=2^{-2\nu}\Gamma(-\nu)/\Gamma(\nu)\ne0.
$$
For example, (9) follows by multiplying $K_\nu=\pi(I_{-\nu}-I_\nu)/(2\sin\pi\nu)$ by its normalization $2^{1-\nu}z^\nu/\Gamma(\nu)$ and expanding the two $I$ series. The gamma reflection formula gives the displayed constants.

By (8) every mixing order differs from $\nu_0$ by a nonnegative integer, so (9) implies that $H$ itself has the local form $A_*(z^2)+z^{2\nu_0}B_*(z^2)$; the constants from scaling $z\mapsto cz$ and the additional powers $z^{2j}$ are absorbed into these analytic functions. Under a counterclockwise half-turn around zero ($\log z\mapsto\log z+\pi i$), the first term is unchanged and the second is multiplied by $p=e^{2\pi i\nu_0}$. This is a local analytic-continuation statement, not an assertion that the real even characteristic function equals its analytic continuation on negative reals.

Fix sufficiently small $u>0$ and continue from $u$ along one and two such half-turns. In (9), $A_\nu^*(z^2)\to1$ and $z^{2\nu} B_\nu^*(z^2)\to0$ uniformly along these arcs for the fixed $\nu_0$. Thus the generating function $k_{\nu_0}$ stays in the disk $|w-1|<1/2$ for all these arcs, so its real-positive power $c$ has a single analytic continuation there via the logarithm near 1. The equality (8) continues along the arcs by the identity theorem; no global branch of a power is assumed.

Write $A=A_{\nu_0}^*(u^2)$, $Y=u^{2\nu_0} B_{\nu_0}^*(u^2)/A$. For small $u>0$, $A\to1$, $Y\to0$ and $Y\ne0$. If $H_\ell$ and $G_\ell^c$ are the values of the continued mixture and power after $\ell=0,1,2$ half-turns, we have
$$
 H_2-(1+p)H_1+pH_0=0,\qquad G_\ell^c=A^c(1+p^\ell Y)^c .
$$
The first equality follows from the two monodromy factors 1 and $p$; the second is the branch just specified. Applying the first relation to the second gives
$$
 0=A^c\sum_{k\ge0}\binom{c}{k}Y^k
     [p^{2k}-(1+p)p^k+p].
\tag{10}
$$
For $k=0,1$ the bracket vanishes. For $k=2$ it equals $(p^2-1)(p^2-p)\ne0$, since $p\ne1,-1$. If $c\ne1$, the coefficient $\binom c2=c(c-1)/2$ is nonzero. The remaining terms for $k\ge3$ are $O(|Y|^3)$ by the convergent binomial series and the bounded powers of $p$. Divide (10) by $A^cY^2$ and let $u\downarrow0$; the nonzero second coefficient gives a contradiction. Thus $c=1$ is necessary for every positive noninteger order that is not a half-integer.

### 3. Positive integer orders

If $\nu_0=m\in\mathbb N$, the integer-order expansion DLMF 10.31.1 gives
$$
 k_m(z)=A_m^*(z^2)+z^{2m}\log z\,B_m^*(z^2),
\tag{11}
$$
where the functions of $z^2$ are analytic near zero, $A_m^*(0)=1$ and $B_m^*(0)=(-1)^{m+1}2^{1-2m}/(\Gamma(m)m!)\ne0$. The constant $\log 2$ in the textbook expansion has been absorbed into the analytic term. Every order $m+j$ in (8) is an integer; scale $c$ similarly contributes only $\log c$ to the analytic term. Hence $H$ has local form $A_*(z^2)+z^{2m}\log z B_*(z^2)$. Continued by $\ell$ half-turns, $\log z$ increases by $\ell\pi i$, so the second forward difference is zero:
$$
 H_2-2H_1+H_0=0.
$$
For the generating factor, put $g=k_m(u)$, $D=\pi i u^{2m}B_m^*(u^2)\ne0$ for all sufficiently small $u$. The values after the half-turns are $g+\ell D$. Uniformly along the arcs the generating factor tends to 1 because $u^{2m}(|\log u|+2\pi)\to0$; the same legitimate continuation of its power near 1 applies. Therefore the equality of the mixture and power gives
$$
 0=(g+2D)^c-2(g+D)^c+g^c
  =c(c-1)g^{c-2}D^2+O(|D|^3).
$$
The Taylor expansion and error constant are uniform for these $g\to1$ and $D\to0$ with fixed $c>0$. Dividing by $D^2$ and letting $u\downarrow0$ again forces $c=1$.

### 4. Positive half-integer orders and positive cases

For $\nu_0=m+1/2$ with integer $m\ge1$, all orders in the finite support (8) are half-integers. Berg–Vignat's formula (2) p.3 says $k_{\ell+1/2}(u)=e^{-u}q_\ell(u)$ for their nonconstant normalized Bessel polynomial $q_\ell$ of degree $\ell\ge1$ ($q_0=1$), with $q_\ell(0)=1$. Equation (8) reduces to
$$
 q_m(u)^c=P(u)=\sum_{j=0}^J p_j q_{m+j}(cu)
\tag{12}
$$
for a polynomial $P$ and positive real $u$. This is the setting already excluded for noninteger $c$ by Berg–Vignat Theorem 3, and our support reduction is what allows its use for completely arbitrary mixing.

Here is also a short direct argument, avoiding any global choice of a complex power. Differentiating (12) along positive real $u$, where $q_m(u)>0$, gives the polynomial identity
$q_mP'=c q_m'P$.
The polynomial $q_m$ has some complex root $z_*\ne0$ since $m\ge1$ and $q_m(0)=1$. It is simple: on $\mathbb C\setminus\{0\}$ the corresponding locally continued solution $K_{m+1/2}(z)$ of the modified Bessel differential equation $z^2w''+zw'-(z^2+\nu^2)w=0$ is a nonvanishing analytic factor times $q_m(z)$ near the root (by the half-integer identity). If both function and derivative vanished at the ordinary point $z_*\ne0$, uniqueness for the second-order ODE would give the zero solution, impossible. Write $q_m(z)=(z-z_*)q_1(z)$ and $P(z)=(z-z_*)^r P_1(z)$, with $q_1(z_*)P_1(z_*)\ne0$ and integer $r\ge0$ (the polynomial $P$ is nonzero by (12)). If $r=0$, the identity at $z_*$ contradicts $c>0$; if $r\ge1$, compare coefficients of $(z-z_*)^r$ to conclude $r=c$. Thus $c\in\mathbb N$. This reproduces the known discrete obstruction on the finite grid after the new reduction; it is not claimed as a new obstruction in its own right.

For $c=1$ choose a point mass at $\nu_0$. For $\nu_0=1/2$ use $k_{1/2}(u)=e^{-u}$, so all $c>0$ are represented by a point mass at $1/2$. For $\nu_0=m+1/2$, $m\ge1$, and $c=N\in\mathbb N$, Berg–Vignat Theorem 1 gives the law of $N^{-1}\sum_{i=1}^{N}X_i$, with iid spherical Student $f_{\nu_0,d}$, as a convex combination of Student $f_{j+1/2,d}$ for $m\le j\le Nm$. Rescale by $N$ to get precisely the fixed-scale mixture asserted here; their coefficients are nonnegative and sum to one, independent of $d$. This is prior, as are earlier finite inverse-gamma convolution constructions. Together with the necessity above this proves the classification for every $d$.

## Relation to inverse-gamma literature

The inverse-gamma distribution with shape $\nu$ and scale $b>0$ has Laplace transform $k_\nu(2\sqrt{bs})$. Thus, by injectivity of Laplace transforms (or equivalently the Gaussian variance-mixture representation already used by Berg–Vignat), the fixed-scale question is equivalent to whether the $c$-fold convolution power of an inverse gamma of shape $\nu_0$, scale $b$, is a mixture over shapes with common scale $c^2 b$. The theorem supplies that same equivalent classification; it is not a separate historical result. It does not concern inverse-gamma mixtures with simultaneously variable shape and scale or other mixture families.

## Related Work

[Walker and Saw (1978)](https://doi.org/10.1080/01621459.1978.10480117) obtained earlier finite mixture constructions for odd degrees. [Girón and del Castillo (2001), Theorems 1–2 and Corollaries](https://rac.es/ficheros/doc/00043.pdf#page=5) gave finite inverse-gamma convolution formulas for half-integer shapes and claimed positivity of the coefficients; [Berg and Vignat (2005), p. 3](https://arxiv.org/pdf/math/0506458v1#page=3), noted that a proof of positivity was missing. [Berg and Vignat's linearization theorem (2005 preprint), Theorem 2.6](https://arxiv.org/pdf/math/0506458v1#page=5), already supplies the positive integer-time odd-degree case, preceding Cufaro Petroni. [Atia and Zeng (2012), Theorem 1 and Corollaries 3, 5](https://arxiv.org/pdf/1109.4660v1) obtained explicit single-sum linearization coefficients and convolution identities on the odd-degree grid; [Benabdallah and Atia (2018)](https://doi.org/10.1142/S1793557118500808) gave further coefficient formulas and positivity results, and [Atia (2024)](https://doi.org/10.3390/sym16060737) studied recurrences, matrix linearization coefficients and their inverses. These refinements concern the polynomial construction, not the exclusion of arbitrary-order mixtures.

[Berg and Vignat (2008)](https://arxiv.org/pdf/0803.3198v1) proved the positive integer-time odd-degree case (Theorem 1), the precise tail asymptotic for every positive order and time (Theorem 2), and noninteger-time failure for discrete odd-degree mixing (Theorem 3). The present proof uses these results and the classical Bessel expansions in the [NIST DLMF, Chapter 10](https://dlmf.nist.gov/10). The new steps are the finite-grid reduction for arbitrary mixing and the exclusion of non-half-integer orders at every time other than 1.

The exact later formula of [Berg and Vignat (2010), Eq. (2) and Theorem 3](https://arxiv.org/pdf/0906.3037v1), for sums of two Student vectors of arbitrary degrees uses a different family of densities, proportional to
$$
 \|x\|^{2n}(1+\|x\|^2)^{-\eta-n-d/2},
$$
rather than ordinary Student densities of common scale. This is compatible with the classification. [Podgórski and Wallin (2016)](https://doi.org/10.1080/03610926.2013.821489) classified convolution-invariant subclasses of generalized inverse Gaussian mixing distributions and generalized hyperbolic laws, using related Bessel asymptotics ([author version, Paper B, pp. 59–62, Lemmas 1–2 and Theorem 4/Corollary 1](https://lucris.lub.lu.se/ws/portalfiles/portal/6123183/4284740.pdf#page=69)). Their result concerns closure within a single distributional subclass, not arbitrary mixing over Student orders at a common scale. Recent work on [simulation of Student–Lévy processes (2018)](https://doi.org/10.1007/s00180-018-0814-y), [parameter estimation (2024)](https://doi.org/10.1016/j.csda.2024.107933) and [moment-matching approximations for t-differences (2026)](https://doi.org/10.1080/02664763.2026.2779812) considers numerical representations or approximations, distinct from the fixed-scale shape-mixture classification here.

## AI Usage

OpenAI Dot developed the finite-support argument and the local analytic-continuation obstructions, and examined the original problem and related literature.

## AI Reviewers

An independent OpenAI Dot reviewer checked the fixed-scale formulation, the classification proof and the related literature.

[References](refs.bib)
