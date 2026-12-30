# The sharp fractional Bernstein threshold in \(L_0\) (2014)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

## Original question

Arestov and Glazyrina, [Bernstein–Szegő inequality for fractional derivatives of trigonometric polynomials (2014)](https://www.mathnet.ru/php/archive.phtml?jrnid=timm&option_lang=eng&paperid=1026&wshow=paper), printed p. 23 after Eq. (1.25), conjectured the threshold for the classical Bernstein constant. [Leont'eva (2023), Conjecture 2, p. 415](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=eng&paperid=9822&what=fullteng#page=6) explicitly gives the pure Weyl admissible set as the positive integers below \(2n-2\) together with the whole interval \([2n-2,\infty)\).

For a complex trigonometric polynomial \(f(t)=\sum_{k=-n}^n c_ke^{ikt}\) define
\[
D^\alpha f(t)=\sum_{0<|k|\le n}(ik)^\alpha c_ke^{ikt},\quad
\|f\|_0=\exp\left(\frac1{2\pi}\int_0^{2\pi}\log|f(t)|\,dt\right).
\]
The powers use the principal branch, with the zero-order operator dropping the constant term as in Eq. (1.8) of the original paper.

## Theorem

For every \(n\ge2\), the estimate \(\|D^\alpha f\|_0\le n^\alpha\|f\|_0\) for all trigonometric polynomials of degree at most \(n\) holds exactly at
\[
\alpha\in\{1,2,\ldots,2n-3\}\cup[2n-2,\infty).
\]
For \(n=1\) every \(\alpha\ge0\) is admissible. In each admitted case \(n^\alpha\) is sharp. In each excluded case the single polynomial \(h(t)=4^n\cos^{2n}(t/2)\) violates the estimate.

Sufficiency at positive integers is from [Arestov (1981/1982)](https://doi.org/10.1070/IM1982v018n01ABEH001375); sufficiency at every \(\alpha\ge2n-2\), all \(p\ge0\), is from [Leont'eva (2022)](https://doi.org/10.1016/j.jat.2022.105713). Sharpness follows by the monomial \(e^{int}\). The logarithmic-curvature proof establishes necessity for positive noninteger orders. The known zero-order case is included for completeness.

## A positive logarithmic curvature

Set \(h(t)=e^{-int}(1+e^{it})^{2n}\), hence \(\|h\|_0=1\) by Jensen's formula. For \(0<s<2n\) put
\[
I(s)=\int_0^\infty h(\pi-u)u^{-1-s}\,du.
\]
It is strictly positive and finite because \(h(\pi-u)=O(u^{2n})\) at zero and is bounded at infinity. For noninteger \(s\) let \(m=\lfloor s\rfloor\). For \(\operatorname{Re}z>0\), \(m+1\) integrations by parts and the gamma integral give
\[
\int_0^\infty \left[e^{-zu}-\sum_{j=0}^m\frac{(-zu)^j}{j!}\right]u^{-1-s}\,du=\Gamma(-s)z^s.
\]
Boundary terms vanish: the Taylor remainder is \(O(u^{m+1})\) near zero and \(O(1+u^m)\) at infinity, with the corresponding differentiated bounds for integration by parts. The original integrand bounds hold uniformly for bounded \(z\) with nonnegative real part, so dominated convergence extends the identity to \(z=ik\) including \(k=0\). Multiply by \(c_ke^{ik\pi}\) and sum over the finite Fourier modes of \(h\). Every Taylor term vanishes by \(h^{(j)}(\pi)=0\) for \(j<2n\). Writing \(H_s=D^s h\), we have
\[
H_s(\pi)=I(s)/\Gamma(-s).
\]
For noninteger \(0<\alpha<2n-2\), \(H_\alpha'=H_{\alpha+1}\) and \(H_\alpha''=H_{\alpha+2}\). All are real-valued by conjugate symmetry. The gamma recurrence and Cauchy–Schwarz, \(I(\alpha+1)^2\le I(\alpha)I(\alpha+2)\), imply
\[
\begin{aligned}
(H_\alpha H_\alpha''-(H_\alpha')^2)(\pi)
&=\frac{(\alpha+1)(\alpha+2) I(\alpha)I(\alpha+2)-(\alpha+1)^2 I(\alpha+1)^2}{\Gamma(-\alpha)^2}\\
&\ge\frac{(\alpha+1)I(\alpha)I(\alpha+2)}{\Gamma(-\alpha)^2}>0 .
\end{aligned}
\]
Since \(H_\alpha(\pi)\ne0\), this proves \((\log|H_\alpha|)''(\pi)>0\).

## The unit-circle obstruction

Write \(P(z)=z^nH_\alpha(t)\), \(z=e^{it}\). Both the leading and constant coefficients of \(P\) have modulus \(n^\alpha\). If its \(2n\) roots were all \(e^{it_j}\) on the unit circle, then
\[
|H_\alpha(t)|=n^\alpha\prod_{j=1}^{2n}|2\sin((t-t_j)/2)|.
\]
At \(t=\pi\) no factor vanishes, and the second logarithmic derivative is \(-\frac14\sum_j\csc^2((\pi-t_j)/2)<0\), a contradiction. Some root is off the circle. The product of root moduli is one, so some root lies outside the circle. Jensen's formula gives
\[
\|D^\alpha h\|_0=n^\alpha\prod_{j=1}^{2n}\max(1,|z_j|)>n^\alpha\|h\|_0.
\]
For \(\alpha=0\), \(D^0h=h-c_0\), where \(c_0\) is the mean of \(h\), strictly between its maximum and minimum. Strict monotonicity on each half-period gives exactly two simple zeros per period. For \(n\ge2\), \(z^n D^0h\) therefore has fewer than \(2n\) unit-circle zeros (counting multiplicities); the same product and Jensen argument applies. The \(n=1\) case is covered by the known sufficiency at threshold zero.

## Related work and scope

The original 2014 paper settled the case \(n=2\). Its Theorem G (p. 24), Theorem 3 and Eqs. (2.14)–(2.18) (p. 26) also give the Szegő-composition reduction and the extremal polynomial \(h\) used here. [Leont'eva (2013), Theorem 1, Eq. (9)](https://www.mathnet.ru/eng/timm946) proves that the order-zero best constant is at least \(\tfrac14\binom{2n}{n}>1\) for every \(n\ge2\); the order-zero argument above is included for completeness. Her [2016 conference paper, Eq. (15), p. 174](https://www.ceur-ws.org/Vol-1662/appr1.pdf#page=5) explicitly identifies the same pure Weyl extremizer. Her [2018 paper, §2.2, Eqs. (2.1)–(2.6)](https://doi.org/10.1134/S0001434618070271) uses the Marchaud representation and integration by parts on this polynomial to obtain logarithmic asymptotics for fixed noninteger \(\alpha\) as \(n\to\infty\).

[Popov (2021), p. 245](https://vzmsh.math-vsu.ru/files/vzmsh2021.pdf#page=245) announces the classical bound for the admitted orders and \(n\le10\), following earlier announcements for smaller degrees; Leont'eva (2023), p. 415, discusses these announcements in connection with Conjecture 2. Leont'eva's [separate 2022 paper, Theorem 1](https://doi.org/10.21538/0134-4889-2022-28-4-128-136) establishes a strict excess for some angle \(\theta\) when \(0\le\alpha<n\), not necessarily \(\theta=0\). Her 2023 work proves the Riesz and conjugate Riesz classifications, including a positive Mellin representation of the alternating moment sum (Lemma 2), signs of the Riesz derivative and its second derivative at \(\pi\) (Lemma 4), and the same two-zero argument at order zero (§4.1).

The remaining pure Weyl necessity for positive noninteger orders is established here by combining three Marchaud moments using Cauchy–Schwarz to force strictly positive logarithmic curvature. The previously established extremal reduction, sufficiency, order-zero case, and special derivative classifications are not new parts of this result. The result concerns the \(L_0\) constant (or simultaneous bound for all \(p\ge0\)), not the exact constant separately for each fixed \(p>0\). No absolute priority over all subsequent literature is asserted.

## AI Usage

OpenAI Dot developed the Marchaud-integral and logarithmic-curvature proof, checked the historical question and screened related work.

## AI Reviewers

An independent OpenAI Dot review checked the gamma identities, signs, endpoint cases, Jensen argument and exact conjecture statement. No external or formal verification is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
