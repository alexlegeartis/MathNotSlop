# A converse random-index limit theorem (2002)

Written by Alexey Kravatskiy. Research led by OpenAI Dot.

## Original question

Let \(S_j\) be the partial sums of i.i.d. real variables. Glynn and Whitt assume \(N(t)/t\to\lambda\in(0,\infty)\) in probability in (1.2), and a centered Gaussian limit for \(S_{N(t)}/\sqrt t\) in (1.3). Equation (1.4) proposes the same limit when \(N(t)\) is replaced by \(\lfloor\lambda t\rfloor\).

> It remains an open problem to determine whether limits (1.2) and (1.3) imply (1.4) more generally, when \(N\) is not a renewal process.
>
> [Glynn and Whitt, §1, p. 200, after (1.4)](https://web.stanford.edu/~glynn/papers/2002/GWhitt02.pdf#page=2).

## Theorem

Let \(X_1,X_2,\ldots\) be i.i.d. real variables, \(S_0=0\), and \(S_n=\sum_{i=1}^n X_i\). Let \(N_n\) be any nonnegative integer-valued random variables with \(N_n/n\to1\) in probability, and let \(b_n>0\) be deterministic. If either \(\{S_{N_n}/b_n\}\) or \(\{S_n/b_n\}\) is tight, then \((S_{N_n}-S_n)/b_n\to0\) in probability. In particular, tightness and weak limits transfer in both directions. No independence or stopping-time condition is imposed on the indices.

## Proof

Define \(\operatorname{clip}(x)=\max(-1,\min(x,1))\) and set
\[
v(a)=\mathbb E\min\{(X_1/a)^2,1\},\quad
m(a)=\mathbb E\,\operatorname{clip}(X_1/a),\quad F(a)=v(a)+|m(a)|.
\]
If \(X_1=c\ne0\) almost surely, tightness on either side forces \(n/b_n\) bounded, since \(N_n/n\to1\). The conclusion follows directly, and is trivial for \(c=0\). Now assume the law is nonconstant.

**Short windows.** If \(nF(a_n)\le C\), consider the \(L=\lceil\delta n\rceil\) increments on each side of \(n\), \(0<\delta<1/2\). With failure probability at most \(2Lv(a_n)\), all these increments divided by \(a_n\) equal their clips. The clipped increments have variance at most \(v(a_n)\); a sum of at most \(L\) means has absolute size at most \(C(\delta+1/n)\). For sufficiently small fixed \(\delta\) and large \(n\), this is at most \(\varepsilon/2\). Kolmogorov's maximal inequality applied in both directions gives
\[
\mathbb P\!\left(\max_{|j-n|\le L}|S_j-S_n|>\varepsilon a_n\right)
\le 2Lv(a_n)(1+4/\varepsilon^2).
\]
For fixed \(\delta\), \(\Pr(|N_n-n|>L)\to0\). Letting \(\delta\) decrease to zero proves that the difference at the random and deterministic indices is \(o_{\mathbb P}(a_n)\).

**Vanishing normalized sums.** Suppose \(a_n\to\infty\) and \(S_n/a_n\to0\) in probability. The characteristic function of \(S_n/a_n\) is \(\phi_n(t)^n\), where \(\phi_n(t)=\mathbb E e^{itX_1/a_n}\). Its deviation from 1 is at most \(\mathbb E\min(2,|S_n/a_n|)\) for \(0\le t\le1\), so \(|\phi_n(t)|^{2n}\to1\) and \(n(1-|\phi_n(t)|^2)\to0\) uniformly there. Use \(1-u\le-\log u\) for the latter implication. Taking \(X'_1\) to be an independent copy, integration in \(t\) gives
\[
 n\mathbb E[1-\operatorname{sinc}((X_1-X'_1)/a_n)]\to0,
\]
where \(\operatorname{sinc}(x)=\sin(x)/x\) has value 1 at zero. For some \(c_0>0\), \(1-\operatorname{sinc}(x)\ge c_0\min(x^2,1)\): the ratio has positive limits at zero and infinity and is positive elsewhere. Therefore \(n\mathbb E\min\{((X_1-X'_1)/a_n)^2,1\}\to0\). Since with positive probability the difference has magnitude bounded above and bounded away from zero, \(n/a_n^2\to0\). Fix \(R\) with \(\mathbb P(|X'_1|\le R)>0\). On \(|X_1|>2R,\ |X'_1|\le R\), the difference has magnitude at least \(|X_1|/2\). Independence and the symmetric bound control the contribution of \(|X_1|>2R\) to \(nv(a_n)\), and the rest is bounded by \(4R^2 n/a_n^2\). Hence \(nv(a_n)\to0\). The normalized sum equals the clipped sum except on a set of probability at most \(nv(a_n)\); the clipped sum has variance at most \(nv(a_n)\) and mean \(nm(a_n)\). It follows that \(nm(a_n)\to0\) and thus \(nF(a_n)\to0\).

**Calibration.** Suppose \(S_{N_n}/b_n\) is tight but \(nF(b_n)\to\infty\) on a subsequence. For \(A\ge1\) we have \(v(b)\le A^2v(Ab)\) and \(|m(b)/A-m(Ab)|\le\Pr(|X_1|>b)\le v(b)\). The middle inequality holds because the rescaled clips agree for \(|X_1|\le b\) and differ by at most 1 elsewhere. Hence \(F(b)\le(A+1)A^2F(Ab)\). By continuity of \(F\) and its limit 0 at infinity, choose the largest \(a_n\ge b_n\) with \(nF(a_n)=1\) along the subsequence. For every fixed \(A\), \(nF(Ab_n)>1\) eventually, so \(a_n/b_n\to\infty\). Also \(a_n\to\infty\) by \(v(a_n)\le1/n\) and positivity and monotonicity of \(v\).

Tightness gives \(S_{N_n}/a_n\to0\); the short-window conclusion gives \(S_n/a_n\to0\); the vanishing-sums conclusion contradicts \(nF(a_n)=1\). Thus \(nF(b_n)\) is bounded and the short-window conclusion applies at scale \(b_n\). For deterministic tightness, first use the proved direction with \(N_n=n\) to bound \(nF(b_n)\), then apply the same window estimate to the given indices.

The arguments also apply along any deterministic sequence of baseline sizes \(n_j\to\infty\). Take arbitrary \(t_j\to\infty\) and set \(n_j=\lfloor\lambda t_j\rfloor\), \(b_j=\sqrt{t_j}\). The assumed random-index Gaussian limit supplies tightness; comparison and Slutsky give the same deterministic-index limit. Thus (1.4) holds, answering the original question.

## Related Work

[Anscombe (1952), Theorem 1](https://doi.org/10.1017/S0305004100076386) transfers a fixed-index limit to a random index under an oscillation condition; [Gut (2012), Theorems 2.1 and 2.3](https://www.diva-portal.org/smash/get/diva2:438123/FULLTEXT01.pdf) explains this direction and its finite-variance i.i.d. specialization. Glynn and Whitt’s Theorem 3.1 gives a regenerative comparison. [Korolev (1994)](https://doi.org/10.1137/1139018) treats inverse transfer with independent random indices. [Tran (2026), Theorem 3.9](https://arxiv.org/abs/2612.13046v1) transfers deterministic limits to dependent indices using a finite-variance clock. Our comparison obtains the needed window oscillation from tightness at the random index, without assuming moments or independence from the indices.

## AI Usage

OpenAI Dot developed the clipped-moment scale calibration and used a maximal inequality and characteristic-function symmetrization to prove the converse comparison.

## AI Reviewers

An independent OpenAI research agent checked the original question, both directions of the arbitrary-scale comparison, and the passage to the stated Gaussian limit.
