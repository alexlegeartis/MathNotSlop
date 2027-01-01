# Nonuniqueness of isotropic random measures with exact scale invariance (2009/2010)

Note 2568 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 30 December 2026; revised 1 January 2027.

## Abstract

We prove that exact local scaling with a common scalar multiplier does not determine a homogeneous isotropic random measure, even up to independent nontrivial scalar factors. For every $0<\gamma<1$, two randomly rotated products of one-dimensional Gaussian chaoses have the same lognormal multiplier. One has a Lebesgue coordinate; both coordinates of the other are singular. Their laws cannot be identified by such factors. This answers the unicity problem of Rhodes and Vargas (2010), posed in 2009.

Let $(\nu_t)_{t\ge0}$ be a convolution family of probability measures on $\mathbb R$ with $\int e^x\,\nu_t(dx)=1$. Write $\psi(q)=\log\int e^{qx}\nu_1(dx)$ in the Laplace-exponent convention of Rhodes and Vargas. Suppose $\psi(1+\varepsilon)<d\varepsilon$ for some $\varepsilon>0$. The exact stochastic scaling relation in their paper [8, p. 242, (1)] is

$$(M(\lambda A))_{A\subset B(0,T)}
\stackrel{\mathrm{law}}{=}
\lambda^d e^{\Omega_\lambda}(M(A))_{A\subset B(0,T)},
\qquad 0<\lambda<1,\tag{1}$$

for all Borel subsets of the ball jointly, where $\Omega_\lambda\sim\nu_{\log(1/\lambda)}$ is independent of the measure on the right. Homogeneity and isotropy mean invariance *in law* under each translation and orthogonal transformation [8, Proposition 2.8, p. 246].

For nontrivial solutions $M,M'$ with the same $T$ and multiplier family, the source asks for nonnegative, non-identically-zero random variables $Y,Y'$, independent of $M,M'$ respectively, satisfying

$$(YM(A))_{A\subset B(0,T)}
\stackrel{\mathrm{law}}{=}
(Y'M'(A))_{A\subset B(0,T)}.\tag{2}$$

The [June 2009 preprint](https://hal.science/hal-00394758v1), p. 2, did not explicitly require a common multiplier or exclude zero factors. We answer the published Open problem 1 [8, p. 242].

**Theorem 1.** For every $0<\gamma<1$, put

$$\nu_t=N(-\gamma^2t/2,\gamma^2t)\quad(t>0),\qquad \nu_0=\delta_0,$$

where the second argument is variance. There are homogeneous isotropic random Radon measures $M,M'$ on $\mathbb R^2$, nonzero almost surely and with mean Lebesgue measure, which satisfy (1) with this common multiplier family and $T=1/4$. For these measures, (2) is impossible for any finite nonnegative independent factors with $Y'$ not identically zero, even if $Y$ is allowed to be identically zero.



**Proof.**

### One-dimensional inputs

For $0<\alpha<1$, let $\mu_\alpha$ be the lognormal Bacry–Muzy cone chaos of integral scale one [3]. On $\mathbb R\times(0,\infty)$ take Gaussian white noise with control measure $dy\,ds/s^2$. Let $X_\ell(x)$ be the noise integrated over the cone $s\ge\ell$, $|y-x|\le\min(s,1)/2$. For $0<\ell\le1$, its covariance at separation $r=|x-x'|$ is

$$g_\ell(r)=\int_\ell^\infty(\min(s,1)-r)_+\,\frac{ds}{s^2}
=\begin{cases}
\log(1/\ell)+1-r/\ell,&0\le r\le\ell,\\
\log(1/r),&\ell\le r\le1,\\
0,&r\ge1.
\end{cases}$$

For $\ell>1$ the same integral gives $g_\ell(r)=(1-r)_+/\ell$. The chaos is the limit as $\ell\downarrow0$ of $\exp(\alpha X_\ell(x)-\alpha^2g_\ell(0)/2)\,dx$. Bacry and Muzy [3, Theorems 1 and 2 (preprint p. 8)] give an almost-sure Radon limit for this cone construction, with mean interval length if $\zeta(1+\varepsilon)>1$. Here $\zeta(q)=q-\alpha^2(q^2-q)/2$, so this moment condition holds for a sufficiently small $\varepsilon>0$ whenever $\alpha^2<2$. We use only $\alpha^2<1$, where the second-moment density is bounded by $\max(1,r^{-\alpha^2})$, locally integrable in one dimension. The finite-cutoff measures are positive martingales along decreasing cutoffs. The covariance depends only on the separation, giving stationarity; uniqueness of locally finite Borel measures then gives mean $dx$ on all Borel sets.

The chaos charges every nonempty open interval almost surely. This is the standard full-support argument [9, pp. 327–328, Eq. (2.8)]: deleting the noise above any fixed positive height multiplies the remaining-strip chaos by a continuous strictly positive function on bounded sets. The event that an interval has mass zero therefore belongs, up to null events, to the tail sigma-field of the independent vertical strips. This field is trivial; the mean mass is the interval length, so the zero-mass event has probability zero. Apply this to a countable base of intervals.

The measure is also singular to Lebesgue measure. Indeed the standard thick-point theorem [9, Theorems 4.1 and 4.2, p. 340] with $q=1$ gives a full-mass carrier of Hausdorff dimension $1-\alpha^2/2<1$. The conditions of that theorem hold for the cones above: their limiting logarithmic covariance is $\log^+(1/r)$, their increments in decreasing cutoff are independent at each fixed $x$, and the covariance of two different cutoffs $\eta<\ell$ is $g_\ell(r)$. The displayed formula bounds this covariance above and below by $\log^+(1/(r+\ell))$ up to an absolute constant, as required in [9, (4.2)]. The spatial increment variance is at most $2|x-x'|/\ell$, which verifies the smooth-approximation condition [9, Definition 3.4]. On compact sets of positive cutoffs the variance of a field increment in $(\ell,x)$ is bounded by a constant times $|\ell-\ell'|+|x-x'|$, by the control measure of the symmetric difference of the cones. Gaussian higher moments and Kolmogorov's criterion give joint continuity there. The all-cutoff formula also gives the bounds for $\ell>1$; the Radon limit for all $\alpha^2<2$ is the existence theorem just cited. Thus every approximation hypothesis of the thick-point theorem holds. The result can be applied on each bounded interval; countably many intervals and Borel null supersets give a Borel null carrier of $\mu_\alpha$ on the whole line almost surely.

Put $I=[-1/4,1/4]$. The one-dimensional law on $I$ is

$$(\mu_\alpha(\lambda A))_{A\subset I}
\stackrel{\mathrm{law}}{=}
\lambda e^{Z_\alpha}(\mu_\alpha(A))_{A\subset I},\qquad
Z_\alpha\sim N(-\alpha^2t/2,\alpha^2t),\quad
t=\log(1/\lambda),\tag{3}$$

with the scalar independent of the measure. This is the joint scaling of [9, Theorem 2.16, p. 331, Eq. (2.14)] at integral scale one (see also [3, Theorem 4 and §5.3, preprint]). In particular $I$ lies in the open ball of radius $1/2$ in dimension one. To see the normalization directly from this construction, notice that for $0\le r\le1$, $g_{\lambda\ell}(\lambda r)=t+g_\ell(r)$. Hence the scaled cutoff Gaussian field on $I$ is equal in law to the original cutoff field plus an independent $N(0,t)$ scalar. The normalization of the exponential and the Jacobian $\lambda$ give (3) at the cutoffs. The Radon limit gives the identity in law of measures (the deterministic interval endpoints have zero mass almost surely by the mean measure). The value at $\lambda=1$ is the identity with $Z_\alpha=0$.

For $\alpha=0$ set $\mu_0=dx$. It obeys all the same local scaling, mean, full-support and stationarity assertions, with deterministic $Z_0=0$.

### Two solutions

Take independent chaos measures and independent Haar orthogonal matrices $Q,R\in O(2)$, each independent of its own factors. Define

$$M=Q_\#(\mu_\gamma\otimes dx),\qquad
M'=R_\#(\mu^{(1)}_{\gamma/\sqrt2}\otimes\mu^{(2)}_{\gamma/\sqrt2}).\tag{4}$$

Products are locally finite Radon measures. Product evaluation is measurable, first on rectangles for finite restrictions, then by a monotone class and compact exhaustion. The corresponding parameter-dependent section argument gives joint measurability of the orthogonal pushforward.

Both products have mean planar Lebesgue measure: on rectangles, independence makes expectation of a product equal the product of expectations, and the rectangle evaluations determine the measure. Orthogonal pushforward preserves Lebesgue measure. The unrotated products are stationary since the factors are stationary and independent. For a fixed orientation $Q$, translation by $a$ of the rotated product corresponds to translation by $Q^{-1}a$ of the product. Thus the rotated measures are also stationary in law. Left invariance of normalized Haar probability on the compact group $O(2)$ [4, Theorem 2.10] gives isotropy. Both measures charge the ball $B=B(0,1/4)$ almost surely, since $B$ contains $(-1/8,1/8)^2$, both factors have full support, and $B$ is rotation invariant.

We now apply (3) independently in the two coordinates. For a product with parameters $\alpha,\beta$, its restriction to $I^2$ satisfies the joint law with scalar $\lambda^2e^{Z_\alpha+Z_\beta}$, because the two independent one-dimensional identities determine the law of the product. The logarithm has mean $-(\alpha^2+\beta^2)t/2$ and variance $(\alpha^2+\beta^2)t$, by addition of independent Gaussians. The pair of logmultipliers is independent of both measures on the right. For the first product of (4), $(\alpha,\beta)=(\gamma,0)$; for the second, both equal $\gamma/\sqrt2$. In each case $\alpha^2+\beta^2=\gamma^2$.

Since $B\subset I^2$ and orthogonal maps commute with dilation and preserve $B$, restriction to $B$ and rotation preserve the joint law; the rotation on the right can be chosen independently of the scalar. Thus (1) holds for each measure in (4), with the identical prescribed $\nu_t$. The Gaussian convolution rule [6, p. 90] gives the convolution property in [8, Eq. (2)]. Completing the square in the ordinary Gaussian density gives $\int e^x\nu_t(dx)=1$ and

$$\psi(q)=\frac{\gamma^2}{2}(q^2-q).$$

In particular $\psi(2)=\gamma^2<2$, so the source nondegeneracy condition holds with $d=2,\varepsilon=1$.

### Why independent scalar factors cannot identify the laws

We distinguish the laws without recovering the random orientations. Let $\mu$ be any positive Radon measure on $\mathbb R$, and let $\nu_1,\nu_2$ be positive Radon measures, each of full support and each carried by a Borel Lebesgue-null set $S_1,S_2$. For any two orthogonal matrices $Q,R$ and finite constants $c\ge0,d>0$, we claim

$$c\,Q_\#(\mu\otimes dx)|_B\ne
d\,R_\#(\nu_1\otimes\nu_2)|_B.\tag{5}$$

Write $Qe_2$ for the direction of the Lebesgue coordinate of the first product. At least one coordinate $j\in\{1,2\}$ of $R^{-1}Qe_2$ is nonzero, since this vector has unit length. Consider the Borel set

$$E=\{z\in B:(R^{-1}z)_j\in S_j\}.$$

The measure on the right in (5) gives full mass to $E$ within $B$, since the $j$th factor is carried by $S_j$. This mass is strictly positive by full support and the rectangle contained in $B$.

On the other hand, for fixed $x$ in the first product, the condition $(R^{-1}Q(x,y))_j\in S_j$ has the form $a x+b y\in S_j$ with $b\ne0$. Its set of $y$ has one-dimensional Lebesgue measure zero, since an invertible affine map preserves null sets. Tonelli's theorem therefore implies that the left measure in (5) gives zero mass to $E$, regardless of $c$. This proves the claimed incompatibility.

To use (5) for a comparison of distributions, suppose that (2) held. Give the spaces of locally finite Borel measures on the line and plane their evaluation sigma-fields. They are standard Borel spaces by the vague-topology theorem [6, Theorem A2.3(i),(iv), p. 564]; the Borel field of that Polish topology is exactly the evaluation sigma-field. Therefore equality of the jointly indexed values on Borel subsets of $B$ is equality in law of the restricted random measures. Finite products of these spaces, $O(2)$ and the nonnegative real line are again standard Borel. The latent variables consisting of the scalar, the orthogonal orientation and the coordinate measures in each of (4) take values in such spaces.

Apply the transfer theorem [6, Theorem 6.10 and Corollary 6.11, pp. 112–113] to couple the two latent tuples so that the resulting scaled restricted measures agree almost surely, preserving each tuple's marginal distribution. Explicitly, with the first tuple sampled on its marginal space, disintegrate the second tuple conditionally on its resulting measure, and sample that conditional distribution using the first resulting measure and an independent uniform random variable. The measurable diagonal gives almost-sure equality; no moment hypothesis on the scalar factors is needed. Sampling each scalar independently of its entire latent construction is harmless because its joint law with the assembled planar measure is the prescribed product law.

Under the coupling, the Lebesgue factor of the first product is unchanged, and the second product still has two singular full-support factors almost surely. Moreover, $Y'>0$ has positive probability: the second tuple's marginal distribution is unchanged. On the intersection of this event with the probability-one support and singularity events, (5) precludes the asserted equality of the observed measures. This contradiction proves the theorem.
$\square$

## Related work

The one-dimensional chaos, its exact scaling, full support and singularity are classical [3, 5, 9]. Rhodes and Vargas' multidimensional construction [8, Definition 2.4, p. 246] integrates independently scattered noise across orientations in the orthogonal group. Our construction instead assigns a single random orientation to an entire product measure. Its local geometric obstruction survives scalar multiplication despite the common scalar scaling law.

Allez's thesis [1, p. 13] asks the broader classification question for all stationary exactly scale-invariant random measures. Allez, Rhodes and Vargas [2, Theorems 1 and 2 (arXiv v3: Theorems 4 and 10)], and Rhodes, Sohier and Vargas [7, Theorem 16], classify measures under appropriate global star-scale invariance hypotheses. Star-scale invariance involves a spatial field of multipliers, rather than a single common local scalar in (1). In particular, Allez, Rhodes and Vargas [2, Proposition 3, p. 757] (arXiv v3: Proposition 9, p. 6) distinguishes these notions even for Gaussian chaos with a specified local logarithmic covariance. Rhodes and Vargas [9, p. 332, immediately after Eq. (2.16)] also ask how exact scale invariance determines a covariance kernel of an associated Gaussian field. Our examples use one random orientation; ergodicity and a fixed isotropic Gaussian field are not required. The general classification, fixed-covariance question, and other multiplier families or dimensions are not addressed.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/de3afe83af202b000aaa87b2807d401b5cf619d4/results/probability-and-statistics/rhodes-vargas-exact-scale-nonuniqueness/lean) verifies the complete two-dimensional result: actual Radon measures and measurable products and pushforwards, mean Lebesgue measure, homogeneity and isotropy, positivity on the ball, normalized Gaussian multiplier and the joint exact scaling law. It checks the null-carrier separation and the passage from equality of jointly indexed evaluations to equality of laws of restricted measures, for finite nonnegative independent factors, provided the right factor is not identically zero. Five established inputs remain explicit: the one-dimensional chaos properties [3, 5, 9], ordinary Gaussian probability, addition and exponential moments [6, p. 90], Haar existence on $O(2)$ [4, Theorem 2.10], the standard Borel theorem for Radon measure spaces [6, Theorem A2.3(i),(iv)], and the general equal-law coupling theorem [6, Theorem 6.10 and Corollary 6.11]. The classical cone limit and its one-dimensional properties are not constructed in Lean.

Related library results include Mathlib's [Gaussian formulas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Distributions/Gaussian/Real.lean#L495), [Haar measure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L583) and [conditional distribution](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Kernel/CondDistrib.lean#L64), and PaperLib's [regularized-chaos results](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/SpinGlassConformalKPZ/GaussianMultiplicativeChaos.lean#L337) with first and second moments of regularized chaos and the radial $L^2$ threshold. These give classical ingredients, not the full one-dimensional input or the equivalence obstruction. They do not discharge the explicit inputs as stated here; the Haar library is used separately for invariance of Lebesgue measure. All twenty modules were independently replayed and the twenty-three reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original product construction, the geometric separation and formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs, formal coverage and prior results. This is not human peer review.

## Revision history

The same randomly rotated products are distinguished by a shorter deterministic null-carrier comparison and a general equal-law coupling, replacing the earlier local-translation argument. The exact source hypotheses and the five classical inputs are now explicit. The conclusion is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/6fa2e0de02db7fa7024dcdeea5fccb5affad9a5a/results/probability-and-statistics/rhodes-vargas-exact-scale-nonuniqueness/note.pdf).

## References

**[1]** Romain Allez. [The theory of Gaussian multiplicative chaos](https://theses.hal.science/tel-00780270). PhD thesis, Université Paris-Dauphine, 2012.

**[2]** Romain Allez, Rémi Rhodes and Vincent Vargas. Lognormal $\star$-scale invariant random measures. *Probability Theory and Related Fields*, 155(3–4):751–788, 2013. [doi:10.1007/s00440-012-0412-9](https://doi.org/10.1007/s00440-012-0412-9) · [arXiv:1102.1895v3](https://arxiv.org/abs/1102.1895v3).

**[3]** Emmanuel Bacry and Jean-François Muzy. Log-infinitely divisible multifractal processes. *Communications in Mathematical Physics*, 236(3):449–475, 2003. [doi:10.1007/s00220-003-0827-3](https://doi.org/10.1007/s00220-003-0827-3) · [arXiv:cond-mat/0207094v1](https://arxiv.org/abs/cond-mat/0207094v1).

**[4]** Gerald B. Folland. *A Course in Abstract Harmonic Analysis*. Second edition. CRC Press, 2016. [doi:10.1201/b19172](https://doi.org/10.1201/b19172).

**[5]** Jean-Pierre Kahane. [Sur le chaos multiplicatif](https://labmath.uqam.ca/~annales/volumes/09-2/PDF/105-150.pdf). *Annales des Sciences Mathématiques du Québec*, 9(2):105–150, 1985.

**[6]** Olav Kallenberg. *Foundations of Modern Probability*. Second edition. Springer, 2002. [doi:10.1007/978-1-4757-4015-8](https://doi.org/10.1007/978-1-4757-4015-8).

**[7]** Rémi Rhodes, Julien Sohier and Vincent Vargas. Lévy multiplicative chaos and star scale invariant random measures. *The Annals of Probability*, 42(2):689–724, 2014. [doi:10.1214/12-AOP810](https://doi.org/10.1214/12-AOP810) · [arXiv:1201.5219v2](https://arxiv.org/abs/1201.5219v2).

**[8]** Rémi Rhodes and Vincent Vargas. Multidimensional multifractal random measures. *Electronic Journal of Probability*, 15:241–258, 2010. [doi:10.1214/EJP.v15-746](https://doi.org/10.1214/EJP.v15-746).

**[9]** Rémi Rhodes and Vincent Vargas. Gaussian multiplicative chaos and applications: A review. *Probability Surveys*, 11:315–392, 2014. [doi:10.1214/13-PS218](https://doi.org/10.1214/13-PS218) · [arXiv:1305.6221v1](https://arxiv.org/abs/1305.6221v1).
