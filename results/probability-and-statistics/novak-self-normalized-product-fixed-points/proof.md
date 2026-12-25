# All self-normalized product fixed points (Novak, 2007)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

## Original question

[Novak (2007), Eq. (2), p. 96](https://doi.org/10.1016/j.spl.2006.05.020) asks: “The open problem is to describe the class S.” Here S consists of nondegenerate real laws with

\[
X\stackrel d=\frac{cX_1X_2}{\sqrt{X_1^2+X_2^2}},\quad c\ne0,
\]

where the inputs are independent copies. At (0,0) use the continuous extension zero. The [author manuscript](https://www.researchgate.net/publication/222843653_A_new_characterization_of_the_normal_law) p. 2 gives the normal and symmetric two-point examples.

## Theorem

Put \(a=c^2\) and \(s=\operatorname{sgn}c\). If \(a<2\), there is no nondegenerate solution. If \(a=2\), the solutions are precisely the fair laws on \(\{-r,r\}\), \(r>0\). For \(a>2\), choose any finite nonzero positive Borel measure \(\eta\) on \([1,a)\). Define

\[
\nu(B)=\sum_{k\in\mathbb Z}2^{-k}\eta(a^{-k}B\cap[1,a)),\qquad
\mathbb E e^{-tZ}=\exp\left[-\int_0^\infty(1-e^{-tx})\nu(dx)\right].
\]

All solutions are \(X=\varepsilon Z^{-1/2}\), with \(\varepsilon\) independent of \(Z\) and either fair on \(\{-1,1\}\) or constant \(s\).

## Proof

If \(p=\Pr(X=0)\), then \(p=2p-p^2\); nondegeneracy excludes one. Thus \(Z=X^{-2}\) is positive and finite almost surely, and \(Z\stackrel d=(Z_1+Z_2)/a\). For \(L(t)=\mathbb E e^{-tZ}\) and \(\Psi=-\log L\), we have \(\Psi(at)=2\Psi(t)\). Strict increase gives \(a>1\). Iteration shows \(L(t)^{1/2^j}=L(t/a^j)\) is a Laplace transform. Products and the continuity theorem for Laplace transforms, approximating arbitrary positive exponents by dyadic rationals, give infinite divisibility on the positive half-line.

By the classical Lévy–Khintchine representation of nonnegative infinitely divisible laws,

\[
\Psi(t)=bt+\int_0^\infty(1-e^{-tx})\nu(dx),\quad
b\ge0,\quad \int(1\wedge x)\nu(dx)<\infty.
\]

Uniqueness gives \(ab=2b\), \(\nu(aB)=\nu(B)/2\). The restriction to \([1,a)\) is finite and determines the measure by the geometric extension in the theorem. Its small-jump integral is

\[
\int_{(0,1)}x\nu(dx)=\left(\int_{[1,a)}x\eta(dx)\right)\sum_{k<0}(a/2)^k.
\]

The large-jump mass is finite. Thus nonzero \(\eta\) is possible exactly for \(a>2\). For \(a<2\) the only possibility is zero drift and measure, contradicting positivity; for \(a=2\), \(Z=b>0\) is deterministic. For \(a>2\), drift vanishes and \(\eta\ne0\). Conversely the displayed measure satisfies the integrability and scaling constraints and has infinite total mass, so its Laplace law is finite, nonconstant and strictly positive almost surely.

Put \(J(t)=\mathbb E[\varepsilon e^{-tZ}]\). The joint identity gives \(J(t)=sJ(t/a)^2\), hence \(J(0)\in\{s,0\}\). The first case forces constant sign \(s\). In the second, \(|J(t)|=|J(t/a^j)|^{2^j}\to0\). Uniqueness of Laplace transforms of finite measures shows the two measures \(\Pr(Z\in\cdot,\varepsilon=\pm1)\) coincide. Thus the sign is independent and fair. Conversely both choices respect the joint identity (and only the fair sign yields a nondegenerate X when Z is constant).

## Non-Gaussian example at c=2

Take \(a=4\), \(\eta=\delta_1\), so

\[
Z=\sum_{k\in\mathbb Z}4^kN_k,\qquad N_k\sim\operatorname{Poisson}(2^{-k})
\]

independently. The negative scales have finite expected sum, while at nonnegative scales only finitely many variables are nonzero almost surely. Its Lévy measure is atomic, unlike the strictly positive 1/2-stable law of the reciprocal square of a centered normal. The independent fair-sign \(X=\varepsilon/\sqrt Z\) is therefore a non-Gaussian solution at c=2. This does not contradict Novak's theorem assuming normal output.

All positive absolute moments exist: \(\Psi(t)/t^\alpha\), with \(\alpha=\log 2/\log a\), is a positive continuous multiplicatively periodic function with positive lower bound. Consequently \(\mathbb E|X|^{2u}=\Gamma(u)^{-1}\int_0^\infty t^{u-1}e^{-\Psi(t)}dt<\infty\) for every \(u>0\).

## Arity criterion and related work

For the n-fold quotient \(c_n\prod_i X_i/(\sum_i\prod_{j\ne i}X_j^2)^{1/2}\) on laws with no mass at zero, the magnitude equation becomes \(Z\stackrel d=a_n^{-1}\sum_i Z_i\), \(a_n=c_n^2\). The same proof with n instead of 2 gives \(a_n\ge n\); at equality Z is constant, and otherwise its Lévy measure satisfies \(\nu(a_nB)=\nu(B)/n\) with zero drift. The sign is fair and independent, or a deterministic sign satisfying \(\varepsilon=\operatorname{sgn}(c_n)\varepsilon^n\).

If one law works at multiplicatively independent integer arities n and m, let \(H(x)=e^{-\alpha x}\Psi(e^x)\) for \(\alpha=\log n/\log a_n\). This positive continuous periodic function also satisfies \(H(x+\log a_m)=m a_m^{-\alpha}H(x)\). Its upper and positive lower bounds force the multiplier to equal one by iteration. The periods have irrational ratio \(\log m/\log n\), hence H is constant. Thus \(\Psi(t)=Ct^\alpha\), precisely strict positive stability or deterministic magnitude. Conversely those magnitudes with fair signs work at all arities and scale \(c_n=n^{1/(2\alpha)}\). The nonstable binary example works at exactly the powers of two, since every other arity would be multiplicatively independent.

[Melnykov–Chen (2007), Section 2](https://doi.org/10.1016/j.spl.2007.04.023) already uses reciprocal squares and provides strictly stable examples. Its fixed-arity necessity statement needs semistability; the atomic example is a counterexample to that reading, not to the requirement at all arities. Classical infinitely divisible and semistable theory is credited (Sato 1999). We claim the full parametrization of Novak's stated class, not novelty for the underlying transform or an absolute priority claim.

## AI Usage

OpenAI Dot developed the classification, explicit nonstable example and arity criterion, and screened the historical and subsequent sources.

## AI Reviewers

A separate OpenAI Dot review checked the source question, subsequent theorem, Lévy-measure scaling, sign argument and both directions. No human or formal verification is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
