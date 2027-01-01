# Sharp Bernstein exponents for ratios of gamma functions (2019)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

**Abstract.** For $x,h,a>0$, we classify when $(\Gamma(x+h)/\Gamma(x))^a$ is a Bernstein or a complete Bernstein function: $a\le\min(1,1/h)$ and $a\le1/\lceil h\rceil$, respectively. The latter sufficiency follows also from earlier Lévy exponents. Thus the divided gamma power of Qi and Agarwal (2019) is Bernstein exactly for gaps of magnitude at least one. We also classify complete monotonicity for the two functions posed by Qi, Guo and Chen (2006), correcting Chen, Mansour and Zou (2012).

A completely monotone (CM) function is smooth with $(-1)^n f^{(n)}\ge0$ for every integer $n\ge0$. A Bernstein function (BF) is a nonnegative smooth function with CM derivative. A complete Bernstein function (CBF) is equivalently a nonnegative function on the positive half-line with a holomorphic extension to the slit plane $\mathbb C\setminus(-\infty,0]$ mapping the upper half-plane into its closure [13, Theorem 6.2].

Qi and Agarwal [10, §2.1, p. 5, (2.1)] consider, for real $s,t$ and $X>-\min(s,t)$, the divided gamma power
\[
W_{s,t}(X)=\begin{cases}
(\Gamma(X+s)/\Gamma(X+t))^{1/(s-t)},&s\ne t,\\
\exp\psi(X+s),&s=t,
\end{cases}
\]
where $\psi=\Gamma'/\Gamma$ is the digamma function. They ask:

> We guess that the function $W_{s,t}(x)$ is a Bernstein function on $(-\min\{s,t\},\infty)$.

[Qi and Agarwal, §2.1, p. 5 (2019)](https://d-nb.info/1180358589/34#page=5) [10].

Their discussion already cites Elezović, Giordano and Pečarić [5, Theorem 1], whose strict convexity for $0<|s-t|<1$ excludes the Bernstein property. The convex pointwise limit as the gap tends to zero is nonaffine by the estimate below, also excluding the diagonal. We determine the positive range and classify arbitrary powers. For $s\ne t$, put $h=|s-t|$ and $x=X+\min(s,t)$. Reversing $s,t$ leaves $W_{s,t}$ unchanged, so $W_{s,t}(X)=R_{h,1/h}(x)$, where
\[
R_{h,a}(x)=\left(\frac{\Gamma(x+h)}{\Gamma(x)}\right)^a,\qquad x,h,a>0.
\]
We use the positive coordinate $x$ for both function classes.

**Theorem 1.** For $h,a>0$, $R_{h,a}$ is BF if and only if $a\le\min(1,1/h)$, and CBF if and only if $a\le1/\lceil h\rceil$. Consequently, $W_{s,t}$ is Bernstein exactly when $|s-t|\ge1$, and complete Bernstein (in the translated positive coordinate) exactly when $|s-t|$ is a positive integer. In particular neither property holds on the diagonal.

**Proof.** By the Lévy–Khintchine representation of Bernstein functions [13, Theorem 3.2], $f(x)/x$ is nonincreasing for any Bernstein function: the constant term contributes $\alpha/x$, the drift contributes $\beta$, and each jump contributes $(1-e^{-xt})/x=\int_0^t e^{-xu}\,du$. The gamma recurrence gives $\Gamma(x+h)/(x\Gamma(x))\to\Gamma(h)$ as $x\downarrow0$, while the gamma-ratio asymptotic [1, (5.11.12)] gives $\Gamma(x+h)/(x^h\Gamma(x))\to1$ as $x\to\infty$. Hence $R_{h,a}(x)/x$ tends to zero at zero if $a>1$, and to infinity at infinity if $ha>1$. Both contradict positivity and nonincrease. Thus $a\le1$ and $ha\le1$ are necessary.

To prove sufficiency for ordinary Bernstein functions when $h>1$, set $G=R_{h,1/h}$ and put
\[
 q(u)=\frac{1-e^{-hu}}{h(1-e^{-u})}\quad(u>0),\qquad q(0)=1.
\]
Write $\mathcal L f(x)=\int_0^\infty e^{-xu} f(u)\,du$. The digamma integral [11, Lemma 2] yields $(\log G)'=\mathcal L q$. The function $q$ is continuous at zero by the first-order expansion of the exponential. Convexity of the exponential implies $e^{-u}\le 1-1/h+e^{-hu}/h$, so $0<q\le1$. Therefore
\[
 -\frac{d}{dx}\log(G/x)=\frac1x-\mathcal L q=\mathcal L(1-q)
\]
is CM by the Bernstein–Widder theorem. The logarithmically completely monotone function $G/x$ is consequently CM [11, Proposition 1]. In fact, this latter property is already a special case of Ismail, Lorch and Muldoon [6, Theorem 2.4].

We need more than the sign of $G''$: we need all its alternating derivatives. The key is to show that the convolution defect is an increasing function of the Laplace variable. Define
\[
 r_s(u)=\frac{q(su)q((1-s)u)}{q(u)},\quad
 A(u)=u q(u)\int_0^1(1-r_s(u))\,ds,\qquad 0\le s\le1.
\]
By [11, (6), Lemma 1], $l=\log q$ is convex on $(0,\infty)$. Continuity at zero extends convexity to $[0,\infty)$ by a limit, with $l(0)=0$. Thus $l(su)+l((1-s)u)\le l(u)$, so $0<r_s(u)\le1$. For $0<s<1$ and $u>0$,
\[
 (\log r_s)'(u)=s l'(su)+(1-s)l'((1-s)u)-l'(u)\le0
\]
because $l'$ is nondecreasing. This extends to $u=0$ by continuity, and $r_0=r_1=1$. Hence the integral in the definition of $A$ is nondecreasing and lies in $[0,1]$.

The other factor is also nonnegative and nondecreasing: $u q(u)=[u/(1-e^{-u})](1-e^{-hu})/h$, with both factors increasing on $u>0$. For the first factor the derivative has numerator $1-(1+u)e^{-u}\ge0$. At zero the product $u q(u)$ vanishes. We conclude that $A$ is nondecreasing, $A(0)=0$, and $0\le A(u)\le u$. Writing $(q*q)(u)=\int_0^u q(v)q(u-v)\,dv$, substitution $v=su$ gives
\[
 A(u)=u q(u)-(q*q)(u).
\]
Differentiating $G'=G\mathcal L q$ once more and using the convolution identity for Laplace transforms gives
\[
 -G''=G\mathcal L A=\frac{G}{x}\bigl(x\mathcal L A\bigr).
\]
The second factor is CM as well. Indeed, replacing the increasing $A$ by its right-continuous representative changes no Lebesgue integral; $A(0+)=0$ and $A(u)\le u$. Its positive Stieltjes measure satisfies $A(u)=dA([0,u])$ almost everywhere. Tonelli applied to $x\int_0^\infty e^{-xu}\int_{[0,u]}dA(v)\,du$ gives the Laplace transform $\int e^{-xv}\,dA(v)$, finite because $A\le u$. Thus $x\mathcal L A$ is CM. This is the classical Laplace–Stieltjes representation, also used, for example, in the proof of [7, Proposition 4.1].

Products of CM functions are CM, so $-G''$ is CM. Since $G'=G\mathcal L q>0$, all the CM inequalities for $G'$ follow, including the zeroth order. Thus $G$ is BF. The composition theorem [13, Proposition 3.6(iii)] gives the BF property of $G^{ha}=R_{h,a}$ for $0<ha\le1$. For $0<h\le1$ and $0<a\le1$, we will obtain the stronger complete Bernstein property below.

For the complete Bernstein classification, let $L$ be the holomorphic logarithm of Gamma on $\mathbb C\setminus(-\infty,0]$, real on the positive half-line. For $z=x+iy$, $y>0$, set $\theta(t)=\pi/2-\arctan((x+t)/y)$. It is the argument of $z+t$, decreasing in $t$, and belongs to $(0,\pi)$. The classical Gauss limit for Gamma [1, (5.8.1), (5.8.2)] gives
\[
 \operatorname{Im}L(z)=\lim_{N\to\infty}\left(y\log(N+1)-\sum_{k=0}^N\theta(k)\right).
\]
For completeness, the logarithms of the Gauss approximants are
\[
 -\log z+z(\log N-H_N)+\sum_{k=1}^N\left(z/k-\log(1+z/k)\right),
\]
using the principal log on the slit plane and $H_N=\sum_{k=1}^N1/k$. The series converges locally uniformly there, since the terms are $O(k^{-2})$ on compact sets, and $H_N-\log N\to\gamma$. The limit is holomorphic, real on positive reals, and exponentiates to Gamma by Gauss's formula. Replacing $\log N$ by $\log(N+1)$ does not change it.

Subtracting the two imaginary Gauss limits yields
\[
 \phi_h(z):=\operatorname{Im}(L(z+h)-L(z))
 =\lim_{N\to\infty}\sum_{k=0}^N\bigl(\theta(k)-\theta(k+h)\bigr).
\]
Let $m=\lceil h\rceil$. Every summand is nonnegative, and, since $h\le m$, it is bounded by $\theta(k)-\theta(k+m)$. The latter sum telescopes: the sum of the first $N+1$ differences equals $\sum_{k=0}^{m-1}\theta(k)-\sum_{k=N+1}^{N+m}\theta(k)$, regardless of whether $N+1\ge m$. It is at most $m\pi$. Consequently $0\le\phi_h(z)\le m\pi$.

The canonical extension of $R_{h,a}$ is $F(z)=\exp(a(L(z+h)-L(z)))$. On the upper half-plane its imaginary part is a positive factor times $\sin(a\phi_h(z))$. Hence $F$ is Pick when $am\le1$. This proves complete Bernstein sufficiency, and also the ordinary Bernstein sufficiency still needed for $h\le1$, for which $m=1$.

To prove sharpness, suppose $R_{h,a}$ is CBF. Its BF property already requires $a\le1$ and $ha\le1$. If $am>1$, then $m<h+1$ gives $am<a(h+1)\le2$. Choose the real abscissa $x=-(h+m-1)/2$. The defining inequalities $m-1<h\le m$ ensure $x+k<0<x+h+k$ for every $0\le k<m$. As $y\downarrow0$, each of these first $m$ angle differences tends to $\pi$. All remaining differences are nonnegative, so the phase upper bound and this partial-sum lower bound imply $\phi_h(x+iy)\to m\pi$. Thus, for small positive $y$, $\pi<a\phi_h(x+iy)<2\pi$ and $\operatorname{Im}F(x+iy)<0$. Every possible holomorphic slit-plane extension of $R_{h,a}$ coincides with $F$ by the identity theorem, since they agree on the positive axis. This contradiction proves $am\le1$.

Setting $a=1/h$ in the two classifications yields $h\ge1$ and $h\in\mathbb N_{>0}$ respectively. On the diagonal, the digamma recurrence [1, (5.5.2)] gives
\[
 \frac{\exp\psi(x)}{x}=\exp\psi(x+1)\,\frac{e^{-1/x}}x\longrightarrow0\qquad(x\downarrow0).
\]
A positive function with this limit cannot be Bernstein by the necessary nonincrease of $f(x)/x$. This completes the proof. □

## The earlier question about complete monotonicity

With $h=|s-t|>0$, set $G=R_{h,1/h}$ and write $\omega=(\psi(x+h)-\psi(x))/h$, $P=G'$ and $Q=1/\omega-G$. These are exactly the translated functions in Qi, Guo and Chen [11, Open Problem 2, p. 434, (32)–(33)]. Chen, Mansour and Zou [4, Theorem 1] subsequently asserted that neither was CM for nonzero gaps. The blanket assertion misses the unit gap and the positive range for $P$. The exact classifications are as follows.

**Theorem 2.** For $h>0$,
\[
P\text{ is CM}\iff h\ge1,\qquad Q\text{ is CM}\iff h=1.
\]
By translation these are the classifications for $P_{s,t},Q_{s,t}$ whenever $s\ne t$.

**Proof.** The claim for $P$ is precisely the Bernstein classification of $G$. For $h>1$, $P>1$ is the classical first-order bound from the Gautschi–Kershaw inequalities. Indeed, the theorem of Elezović, Giordano and Pečarić [5, Theorem 1] applied with parameters $1,1+h$ and variable $x-1$ makes $G(x)-x$ strictly concave and increasing; its derivative is positive, since a zero derivative of an increasing concave function would force constancy thereafter. Thus $Q=G(1/P-1)<0$, as also established by Chen, Mansour and Zou [4, Lemma 2 and p. 399]. For $0<h<1$, the digamma recurrence and continuity at the positive arguments $1,h$ give $x\omega\to1/h$ as $x\downarrow0$. The gamma recurrence gives $G/x\to0$ because $1/h>1$. Hence $Q/x\to h>0$ and $Q\to0$ at zero, incompatible with a nonnegative nonincreasing function that is positive at some sufficiently small point. Finally $h=1$ gives $G=x$, $P=1$ and $Q=0$ by the gamma and digamma recurrences. □

## Related work

The positive complete Bernstein range is also a consequence of earlier work on Lamperti-stable processes. For $0<\delta<1$, Kyprianou and Rivero [9, Example 2, (20)] give $R_{\delta,1}$ as a Laplace exponent with the following Lévy density, also obtained from the Lamperti-stable formula [3, Theorem 3.1; 8, (15)]:
\[
 \frac{\delta e^{-\delta t}}{\Gamma(1-\delta)(1-e^{-t})^{1+\delta}},\qquad t>0 .
\]
This is CM by the positive binomial series, so $R_{\delta,1}$ is CBF. For $\delta=1$ it is the identity. With $m=\lceil h\rceil$ and $\delta=h/m$, the gamma factors telescope: $R_{h,a}(x)=\prod_{j=0}^{m-1}R_{\delta,1}(x+j\delta)^a$. Each shifted factor has Pick argument in $[0,\pi]$ before taking its power, so $am\le1$ suffices. This earlier consequence covers the positive CBF range but not its sharp necessity, nor the ordinary Bernstein range $1/\lceil h\rceil<a\le1/h$ for noninteger $h>1$.

Salazar [12, Theorems 3.1, 3.3–3.4] treats the normalized quotient $\Gamma(x+h)/(x^h\Gamma(x))$ and gives a related boundary-sign test. Bouzeffour [2, Theorem 1 and §§4–5] considers shifted square-root arguments and products of their powers. Our proof gives the sharp phase ceiling and treats the additional ordinary Bernstein range through the increasing convolution defect. No new conclusion is claimed for the earlier negative cases of $Q$.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/01d8bcb87faa0b17d3c56bc9e37c56fa64171fe5/results/analysis/qi-agarwal-gamma-ratio-bernstein/lean) covers both theorems in full, including the diagonal and translation, with actual Gamma, real powers, smooth all-order derivative signs and holomorphic Pick extensions. Its five explicit established inputs are log-convexity [11, Lemma 1], the holomorphic Gauss log-Gamma formula, Laplace and Laplace–Stieltjes calculus, class and representation theorems [13, Theorems 1.4, 3.2, 6.2 and Proposition 3.6(iii); 11, Proposition 1], and Gamma/digamma regularity, asymptotics, recurrence, integral and first-order bounds [1, §§5.2, 5.5, 5.8, 5.11; 11, Lemma 2; 5, Theorem 1]. The increasing defect and sharp phase ceiling are derived, not assumed. The [PaperLib formalization](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Analysis/CompletelyMonotone/GeometricMean.lean#L297), using Tau Ceti's Bernstein and Pick machinery, verifies related shifted powers, weighted geometric means and rescaling of CBFs, not this classification; it is not imported or replayed. Twelve modules were independently replayed and thirty-six axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the convolution and Pick arguments, revised proof and Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying twelve modules. This is not human peer review.

## Revision history

This revision replaces the integration-from-infinity argument by logarithmic complete monotonicity, uses the Stieltjes measure of the defect, and gives a finite Gauss telescope with an explicit boundary point. The original diagonal case is made explicit and prior credit and verification are added. The conclusions are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/qi-agarwal-gamma-ratio-bernstein/note.pdf).

## References

[1] R. A. Askey and R. Roy. [Gamma Function](https://dlmf.nist.gov/5). Chapter 5, NIST Digital Library of Mathematical Functions.

[2] Fethi Bouzeffour. Complete Bernstein functions from gamma ratios with square root arguments. *Mathematics*, 14(21):3886, 2026. [DOI](https://doi.org/10.3390/math14213886)

[3] M. E. Caballero, J. C. Pardo, and J. L. Pérez. On Lamperti stable processes. *Probability and Mathematical Statistics*, 30(1):1–28, 2010. [Published Theorem 3.1](https://www.math.uni.wroc.pl/~pms/files/30.1/Article/30.1.1.pdf#page=10)

[4] Yi-Chao Chen, Toufik Mansour, and Qian Zou. On the complete monotonicity of quotient of gamma functions. *Mathematical Inequalities and Applications*, 15(2):395–402, 2012. [DOI](https://doi.org/10.7153/mia-15-33)

[5] N. Elezović, C. Giordano, and J. Pečarić. The best bounds in Gautschi's inequality. *Mathematical Inequalities and Applications*, 3(2):239–252, 2000. [DOI](https://doi.org/10.7153/mia-03-26)

[6] M. E. H. Ismail, L. Lorch, and M. E. Muldoon. Completely monotonic functions associated with the gamma function and its $q$-analogues. *Journal of Mathematical Analysis and Applications*, 116(1):1–9, 1986. [DOI](https://doi.org/10.1016/0022-247X(86)90042-9)

[7] Stamatis Koumandos and Henrik L. Pedersen. Some two-parameter families of generalized Bernstein functions. *Monatshefte für Mathematik*, 209:689–703, 2026. [DOI](https://doi.org/10.1007/s00605-026-02161-x) · [arXiv:2507.03551v1](https://arxiv.org/abs/2507.03551v1)

[8] Andreas E. Kyprianou, Juan Carlos Pardo, and Alexander R. Watson. Hitting distributions of $\alpha$-stable processes via path censoring and self-similarity. *The Annals of Probability*, 42(1):398–430, 2014. [DOI](https://doi.org/10.1214/12-AOP790)

[9] Andreas E. Kyprianou and Víctor Rivero. Special, conjugate and complete scale functions for spectrally negative Lévy processes. *Electronic Journal of Probability*, 13:1672–1701, 2008. [DOI](https://doi.org/10.1214/EJP.v13-567) · [arXiv:0712.3588v1](https://arxiv.org/abs/0712.3588v1)

[10] Feng Qi and Ravi P. Agarwal. On complete monotonicity for several classes of functions related to ratios of gamma functions. *Journal of Inequalities and Applications*, 2019:36, 2019. [DOI](https://doi.org/10.1186/s13660-019-1976-z)

[11] Feng Qi, Bai-Ni Guo, and Chao-Ping Chen. The best bounds in Gautschi–Kershaw inequalities. *Mathematical Inequalities and Applications*, 9(3):427–436, 2006. [DOI](https://doi.org/10.7153/mia-09-41)

[12] Domingos S. P. Salazar. Determinacy witnesses in the completely monotone–Stieltjes–Bernstein hierarchy, 2026. [arXiv:2607.09868v1](https://arxiv.org/abs/2607.09868v1)

[13] René L. Schilling, Renming Song, and Zoran Vondraček. *Bernstein Functions: Theory and Applications*. De Gruyter, second edition, 2012. [DOI](https://doi.org/10.1515/9783110269338)
