# A strict Markov inequality gap for polynomials avoiding a central disk (1990)

Note 1307

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 24 December 2026; revised 1 January 2027

## Abstract

We prove Erdős's conjecture, posed in Erdélyi (1990), that excluding all complex zeros from a fixed open disk of radius $0<r<1$ centered at zero strictly improves the leading constant in Markov's inequality for real polynomials of sufficiently large degree. The uniform limiting bound is $(1-\delta)^2$, with $\delta=(r/16)^2/(60\log 5)$. The proof obtains a harmonic growth deficit on a fixed complex strip and converts it to a lower-degree polynomial approximation.

For a real polynomial $p$, write $\|p\|=\max_{x\in[-1,1]}|p(x)|$. In the notation of Erdélyi [3, §1, pp. 321–322], $S_n^0(r)$ is the class of real algebraic polynomials of degree at most $n$ without any complex zero in the open disk $|z|<r$. His bounds establish the order up to constants, but give no strict improvement over Markov's constant one for small fixed $r$. Erdélyi records the question of Erdős [3, §9, p. 334]:

> For all $0<r<1$ there exists a constant $c(r)<1$ depending only on $r$ such that
>
> $$
> \begin{gathered}
> \max_{-1\le x\le1}|p'(x)|\le c(r)n^2\max_{-1\le x\le1}|p(x)|,\\
> (p\in S_n^0(r),\ n\ge n_0(r)).
> \end{gathered}
> $$
>
> [Erdős, in Erdélyi, §9, p. 334 (1990)](https://people.tamu.edu/~terdelyi/papers-online/MCP.pdf#page=14)

We obtain an explicit coefficient gap, by first lowering the exponential growth rate on a complex strip and then transferring this gain to the derivative norm.

**Theorem 1.** For every $0<r<1$ put

$$
\eta=\frac r{16},\qquad \delta=\frac{\eta^2}{60\log 5}.
$$

For each $\varepsilon>0$ there is an $N=N(r,\varepsilon)$ such that every real polynomial $p$ of degree at most $n\ge N$, without zeros in the open disk $|z|<r$, satisfies

$$
\|p'\|\le\bigl((1-\delta)^2+\varepsilon\bigr)n^2\|p\|. \tag{1}
$$

In particular $c(r)=\tfrac12(1+(1-\delta)^2)<1$ answers the conjecture. The stronger uniform limsup of the normalized derivative ratios is at most $(1-\delta)^2$.

*Proof.* The disk condition implies $p(0)\ne0$, so $M=\|p\|>0$. We take $n\ge1$ throughout. Set

$$
f(z)=\frac{p(\cos z)}M,
\qquad h(z)=\frac1n\log |f(z)|
$$

at nonzeros of $f$. Since $p(\cos z)$ is a trigonometric polynomial of order at most $n$, the classical complex growth bound for trigonometric polynomials [7, Lemma 3.1, p. 596] gives

$$
|f(z)|\le e^{n|\operatorname{Im}z|}. \tag{2}
$$

For clarity, multiplying $p((w+w^{-1})/2)$ by $w^n$ gives an ordinary polynomial in $w$, bounded by $M$ on the unit circle. The maximum-modulus principle extends this bound inside the circle. Taking $w=e^{iz}$ proves (2) for $\operatorname{Im}z\ge0$, and conjugation, using real coefficients, proves it for the other half-plane. In particular $h(z)\le|\operatorname{Im}z|$ wherever $f$ does not vanish. We next strengthen the coefficient of $|\operatorname{Im}z|$ in a fixed strip. The key is that near the center $\pi/2$ of the cosine parametrization, the absence of zeros makes $h$ harmonic in a disk of fixed radius.

**A local harmonic deficit.** Let $b=\pi/2$ and $R=r/4=4\eta$. On $|z-b|\le R$ we have $|\cos z|=|\sin(z-b)|<r$. Indeed, for $|w|\le R<1/4$, the power series gives $|\sin w|\le|w|+|w|^3/6+|w|^5/100\le(1+1/6+1/100)|w|<4R$; the remainder bound follows by summing $1/(2j+1)!$ for $j\ge2$. The strict inequality holds even on the closed disk. Thus $f$ is nonvanishing on a neighborhood of that compact disk. The functions $h$ and $H=R-h$ are harmonic there, $H\ge0$ on the disk by (2), and $H(b)\ge R$. Real coefficients give $H(\bar z)=H(z)$.

Put $z_0=b+i\eta$. To bound $H(z_0)$ from below, use the Poisson formula on the circle $|\zeta-b|=R$ at the two opposite points $z_0,\bar z_0$. With $a=\eta/R=1/4$ and $v=\operatorname{Im}(\zeta-b)/R\in[-1,1]$, their Poisson kernels are

$$
\frac{1-a^2}{1+a^2-2av},\qquad
\frac{1-a^2}{1+a^2+2av}.
$$

Their average equals

$$
\frac{(1-a^2)(1+a^2)}{(1+a^2)^2-4a^2v^2}
\ \ge\ \frac{1-a^2}{1+a^2}=\frac{15}{17};
$$

the denominators are positive. Integrate against the nonnegative boundary values of $H$, using the Poisson formula and the mean-value property at $b$ [6, journal Theorem 4.2, (4.1)–(4.2)]. The two values on the left are equal by real symmetry. Hence $H(z_0)\ge(15/17)H(b)\ge15R/17$. Equivalently, $h(z_0)\le2R/17<\eta/2$. This is a fixed positive deficit relative to the global growth allowance $\eta$.

On the upper half-plane, write $u(z)=\operatorname{Im}z-h(z)$ where $f(z)\ne0$. At zeros the inequality $|f(z)|\le e^{n(\operatorname{Im}z-v)}$ for any finite real $v$ is automatic, so no finite logarithm at zeros is required. On the closed disk $|z-z_0|\le\eta$, the function $u$ is harmonic in a neighborhood: this disk lies within the first disk since $2\eta<R$. It is nonnegative, because the disk is contained in the closed upper half-plane. Also $u(z_0)\ge\eta/2$. For any $w$ with $|w-z_0|\le\eta/2$, the Poisson kernel on the circle $|\zeta-z_0|=\eta$ satisfies

$$
\frac{\eta^2-|w-z_0|^2}{|\zeta-w|^2}\ge
\frac{\eta^2-(\eta/2)^2}{(\eta+\eta/2)^2}=\frac13.
$$

Applying the same Poisson and mean-value formulas to $u$ shows $u(w)\ge\eta/6$ on this entire smaller closed disk. In particular

$$
|f(w)|\le\exp\{n(\operatorname{Im} w-\eta/6)\}
\qquad (|w-z_0|\le\eta/2). \tag{3}
$$

**Propagation to the strip.** We propagate (3) toward the real line by an explicit Green barrier. Set

$$
G(z)=\log|z-\bar z_0|-\log|z-z_0|,
\quad A=\frac{n\eta}{6\log 5},\quad
V(z)=n\operatorname{Im}z-A G(z).
$$

On $\Omega=\{z:\operatorname{Im}z>0,\ |z-z_0|>\eta/2\}$, the function $V$ is harmonic and continuous on the closure: neither logarithm has a pole there. The finite boundary consists of portions of the real line and the smaller circle. On the real line $G=0$, so (2) gives $|f|\le e^V$. On the circle the triangle inequality gives $|z-\bar z_0|\le |z-z_0|+2\eta=5\eta/2$, hence $G\le\log5$. This and (3) again imply $|f|\le e^V$. At infinity,

$$
G(z)\le\log\left(1+\frac{2\eta}{|z-z_0|}\right)
\le\frac{2\eta}{|z-z_0|},
$$

so for any positive $e$, at sufficiently large $|z|$ we have $AG(z)\le e$ and (2) implies $|f(z)|\le e^{V(z)+e}$.

The maximum principle for the subharmonic function $\log|f|-V$, with value $-\infty$ at zeros, therefore gives $|f(z)|\le e^{V(z)}$ throughout $\Omega$. Precisely, the logarithm of the modulus of a holomorphic function is subharmonic, subtracting a harmonic function preserves subharmonicity, the just verified finite boundary bound is a bound on the boundary limsup by continuity, and the verified estimate at infinity bounds its limsup there by zero. The classical maximum principle applies componentwise, or one can use bounded truncations with boundary tolerance $e$ and send $e\downarrow0$ [1, Theorem 3, Proposition 4, Theorem 5(ii)]. We have proved

$$
|f(z)|\le\exp(n\operatorname{Im}z-A G(z))\qquad(z\in\Omega). \tag{4}
$$

For $z=x+iy$ with $-1\le x\le\pi+1$ and $0<y\le\eta/4$, the imaginary distance to $z_0$ is at least $3\eta/4$, so $z\in\Omega$. If $d=(x-\pi/2)^2+(y-\eta)^2$, then

$$
G(z)=\frac12\log\left(1+\frac{4\eta y}{d}\right).
$$

Here $d>0$ and $d+4\eta y=(x-\pi/2)^2+(y+\eta)^2<10$: the first absolute value is at most $1+\pi/2<3$ and the second is at most $5\eta/4<1$. Since $\log(1+t)\ge t/(1+t)$ for $t\ge0$, this implies in particular $G(z)\ge\eta y/10$. Substituting into (4) gives

$$
|f(x+iy)|\le e^{n(1-\delta)y},\qquad \delta=\frac{\eta^2}{60\log 5}.
$$

The inequality is also valid at $y=0$ by (2). The bound is uniform over the entire strip $|\operatorname{Im}z|\le y_*:=\eta/4$: subtract an integral multiple of $2\pi$ from the real part to reach $[-\pi,\pi]$, negate the complex argument if the real part is negative (cosine is even), and conjugate if needed to make the imaginary part nonnegative. These operations preserve the modulus of $p(\cos z)$, because the polynomial has real coefficients. The resulting real part is in $[0,\pi]$ and imaginary part is $|\operatorname{Im}z|$. In particular the preceding estimate proves

$$
|p(\cos z)|\le M e^{(1-\delta)ny_*}\qquad(|\operatorname{Im}z|\le y_*). \tag{5}
$$

The constants $y_*$ and $\delta$ are independent of $n$ and $p$, and $0<\delta<1$ since $\eta<1/16$ and $\log 5>1/2$.

**Polynomial degree reduction.** It remains to transfer this growth deficit to the derivative norm. Instead of studying endpoint scaling limits, truncate the Chebyshev expansion of $p$ below its original degree. The open filled Bernstein ellipse of parameter $\rho=e^{y_*}>1$ is covered by the cosine strip, equivalently by the Joukowski images $(w+w^{-1})/2$ of the annulus $\rho^{-1}<|w|<\rho$. The polynomial is entire, and (5) bounds it by $M_*=M e^{(1-\delta)ny_*}$ on the ellipse. The standard estimate for Chebyshev projections [8, Theorem 8.2, (8.2), following Theorem 8.1] gives a real polynomial $q_m$ of degree at most $m$ with

$$
\|p-q_m\|\le \frac{2M_*\rho^{-m}}{\rho-1}.
$$

Indeed the coefficients of a real polynomial in the Chebyshev basis are real, and the classical coefficient estimate $|a_k|\le2M_*\rho^{-k}$ for $k\ge1$, together with $\|T_k\|=1$, sums to this bound. Trefethen attributes this projection estimate to Bernstein (1912, §61) [2]. This is an established analytic approximation estimate; the use of (5) in it is what permits a degree reduction proportional to $n$.

Fix $\varepsilon>0$, set $s=\min(\delta/2,\varepsilon/6)>0$, $c=1-\delta+s\in[0,1]$, and take $m=\lfloor cn\rfloor\le n$. The tail estimate gives

$$
\|p-q_m\|\le M\,\frac{2e^{y_*}}{e^{y_*}-1}e^{-sny_*}.
$$

For all sufficiently large $n$, independently of $p$, the right side is at most $(\varepsilon/4)M$. Let $u_*=\varepsilon/4$. The low part satisfies $\|q_m\|\le M(1+u_*)$, and the remainder $p-q_m$ has degree at most $n$ and norm at most $u_*M$. Apply the ordinary Markov inequality [3, (1), p. 321] to both real polynomials, with degrees $m$ and $n$, respectively. The triangle inequality gives

$$
\|p'\|\le m^2(1+u_*)M+n^2u_*M
\le\bigl(c^2(1+u_*)+u_*\bigr)n^2M.
$$

Since $c^2-(1-\delta)^2\le2s\le\varepsilon/3$ and $c^2\le1$, the coefficient is at most $(1-\delta)^2+\varepsilon$. This proves (1) with a degree threshold depending only on $r,\varepsilon$. Finally, taking $\varepsilon=(1-(1-\delta)^2)/2>0$ gives the asserted strict constant. □

## Scope and related work

The zero exclusion is for the central *open* disk, with arbitrary fixed radius in $(0,1)$, and for real polynomial coefficients. Zeros on its boundary are permitted. The proof makes no assertion about the optimal coefficient or the rhombus problem (58) separately posed in [3, p. 334]. Halász [5] treats regions containing the full open interval, including diamonds, obtaining sharp orders, as described in Erdélyi's later survey [4, §4]. Such endpoint/full-interval restrictions are distinct from exclusion of a small central disk. We retain the earlier harmonic-deficit argument, replacing only the final endpoint normal-family step with the classical Chebyshev projection estimate and Markov's inequality. This is a revision of the same result, not a second answer or a claim that the classical inequalities are new.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/fe7a5664d200415766ad7b7239077482252573c6/results/analysis-and-dynamical-systems/erdos-erdelyi-central-disk-markov-gap/lean) verifies the theorem for actual real polynomials, with the original open-disk exclusion on their complex zeros, a uniform threshold in the degree, and both the stated coefficient estimate and the strict conjecture. The five additional mathematical premises are established classical results: the trigonometric growth inequality [7, Lemma 3.1, p. 596], the disk Poisson formula [6, journal Theorem 4.2, (4.1)–(4.2)], the log-modulus comparison principle [1, Theorem 3, Proposition 4, Theorem 5(ii)], Markov's inequality [3, (1), p. 321], and the Chebyshev projection error [8, Theorem 8.2, (8.2)]. Their mathematical applicability is established in the proof. The code defines the polynomial norm and exact zero exclusion, checks the harmonic deficit, kernel estimates, Green barrier (including its finite boundary and infinity conditions), full strip bound, and degree-reduction estimate with these five inputs. All ten modules were independently replayed and the 47 reported declarations use only standard Lean axioms.

The generic [Poisson identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Harmonic/Poisson.lean#L91) is already formalized in Mathlib. The Chebyshev projection estimate is formalized in [LeanFun](https://github.com/TSGut/LeanFun/blob/2eaea2d7b337e9552d0ae85e2cb6e6f309a3a946/LeanFun/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/ComplexSeries.lean#L96) and [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumericalAnalysis/Approximation/BernsteinEllipse.lean#L735). Ordinary Markov's inequality is formalized in [CKMA](https://github.com/bjbraams/lean-CKMA/blob/3110ca31f8fcf54692cdd1e84101fafbd96e291c/CKMA/Analysis/Approximation/Polynomial/Markov.lean#L637), [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Polynomial/Markov.lean#L734), [NLA-lib](https://github.com/NLA-lib/NLAlib/blob/bb05be4f36fd7c9bde9cae588ad1a5eaf4dcdf97/NLAlib/Polynomial/Approximation/Markov.lean#L141), and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/d8f6809379d5b258a01ccf1f333721555bee8a87/TauCeti/Analysis/Polynomial/DerivativeBound.lean#L190). These are earlier formalizations of classical ingredients, not of the present strict central-disk gap. These implementations are not imported; the formal result has the five explicit inputs above.

## AI Usage

OpenAI Dot developed the harmonic deficit and its propagation, replaced the endpoint scaling argument by a Chebyshev projection and Markov estimate, and developed the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence, independently replaying Lean. This is not human peer review.

## Revision history

The endpoint normal-family argument in the first version is replaced by Chebyshev projection and two applications of the ordinary Markov inequality. The harmonic-deficit argument is retained, with the boundary and infinity conditions made explicit. The mathematical conclusions and scope are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a4c1cdc7c2d9bd36807a8653d4c5e02717350415/results/analysis-and-dynamical-systems/erdos-erdelyi-central-disk-markov-gap/note.pdf).

## References

[1] Nicola Arcozzi. [Subharmonic functions](https://www.dm.unibo.it/~arcozzi/subharmonic.pdf). Lecture notes, 2007.

[2] Serge Bernstein. [Sur l'ordre de la meilleure approximation des fonctions continues par des polynômes de degré donné](https://www.persee.fr/doc/marb_0365-0952_1912_num_4_1_3751). *Mémoires de la Classe des Sciences de l'Académie Royale de Belgique*, 4:1–104, 1912.

[3] Tamás Erdélyi. A Markov-Type Inequality for the Derivatives of Constrained Polynomials. *Journal of Approximation Theory*, 63(3):321–334, 1990. [doi:10.1016/0021-9045(90)90124-9](https://doi.org/10.1016/0021-9045(90)90124-9)

[4] Tamás Erdélyi. [Markov–Bernstein type inequalities for polynomials under Erdős-type constraints](https://people.tamu.edu/~terdelyi/papers-online/erdos.pdf). In Gábor Halász, László Lovász, Dezső Miklós, and Vera T. Sós, editors, *Paul Erdős and His Mathematics I*, volume 11 of *Bolyai Society Mathematical Studies*, pages 219–239. Springer, 2002.

[5] Gábor Halász. Markov-Type Inequalities for Polynomials with Restricted Zeros. *Journal of Approximation Theory*, 101(1):148–155, 1999. [doi:10.1006/jath.1999.3363](https://doi.org/10.1006/jath.1999.3363)

[6] Rahim Kargar. On Harnack inequality and harmonic Schwarz lemma. *Canadian Mathematical Bulletin*, 67(4):940–954, 2024. [doi:10.4153/S0008439524000298](https://doi.org/10.4153/S0008439524000298) [arXiv:2312.15232v3](https://arxiv.org/abs/2312.15232v3)

[7] Paul Nevai and Tamás Erdélyi. On the derivatives of unimodular polynomials. *Sbornik: Mathematics*, 207(4):590–609, 2016. [doi:10.1070/SM8469](https://doi.org/10.1070/SM8469)

[8] Lloyd N. Trefethen. [Approximation Theory and Approximation Practice](https://people.maths.ox.ac.uk/trefethen/ATAP/). SIAM, 2013.
