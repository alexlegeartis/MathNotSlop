# Fractional Distant-Pattern Avoidance: the Exact Exponential Limit (2020)

## The question

For \(q\in S_k\) and an integer \(r\ge0\), an occurrence of the distant pattern \(\operatorname{dist}_r(q)\) in \(\pi\in S_n\) consists of indices \(i_1<\cdots<i_k\) such that \(i_{j+1}-i_j\ge r+1\), and the values \(\pi(i_1),\ldots,\pi(i_k)\) have relative order \(q\). Write \(A(n,r,q)\) for the number of avoiders.

In [Conjecture 7.1, p. 29 of his February 2020 preprint](https://arxiv.org/pdf/2002.12322v1#page=29), renumbered [Conjecture 7.3 in the May 2021 revision](https://arxiv.org/pdf/2002.12322v4#page=23) and the [2023 journal article, p. 122](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p098.pdf#page=25), Dimitrov asks whether for each \(q\) and \(0<t<1\) there is a number \(0<w<1\) such that

\[
 \lim_{n\to\infty}
 \left(\frac{A(n,\lfloor tn\rfloor,q)}{n!}\right)^{1/n}=w.
\]

The published version explicitly requires \(k=|q|\ge2\). The restriction \(w<1\) cannot hold when \(t\ge1/(k-1)\) because no distant occurrence is then possible. We prove the existence of the limit throughout the original range and its precise strictness threshold, including the nonvacuous regime.

## Exact limit

A permuton is a Borel probability measure on \([0,1]^2\) with both coordinate marginals uniform. Let \(\mathcal F_q(t)\) consist of permutons whose closed support contains no tuple \((x_i,y_i)_{i=1}^k\) with

\[
 x_{i+1}-x_i>t\quad (1\le i<k),\qquad
 y_i<y_j\ \Longleftrightarrow\ q_i<q_j\quad(i\ne j).
\]

Write \(H(\mu)=D(\mu\Vert dx\,dy)\) for relative entropy: if \(\mu=f\,dx\,dy\), then \(H(\mu)=\int f\log f\), and otherwise \(H(\mu)=+\infty\).

**Theorem 1.** For every \(q\in S_k\), \(k\ge2\), and every \(0<t<1\), the quantity

\[
 I_q(t)=\min_{\mu\in\mathcal F_q(t)}H(\mu)
\]

is finite and is continuous and nonincreasing in \(t\). Moreover,

\[
 \lim_{n\to\infty}
 \left(\frac{A(n,\lfloor tn\rfloor,q)}{n!}\right)^{1/n}
 =\exp(-I_q(t)).
\]

For \(t<1/(k-1)\) the limit lies strictly between \(0\) and \(1\). For \(t\ge1/(k-1)\) it equals \(1\); indeed \(A(n,\lfloor tn\rfloor,q)=n!\) for all \(n\ge1\).

### Existence and the threshold

The space of permutons is compact for weak convergence. The set \(\mathcal F_q(t)\) is closed: a forbidden tuple in the support of a weak limit has relatively open neighborhoods of its points such that every choice from those neighborhoods satisfies the same strict inequalities. Each neighborhood has positive mass for the limit, hence eventually for the approximating measures. Their supports would then contain forbidden tuples. The argument also works for thresholds tending to \(t\), because the strict inequalities have positive margins.

To obtain a finite-entropy member of \(\mathcal F_q(t)\), partition each axis into \(m\) equal intervals with \(1/m\le t\). Put mass \(1/m\) uniformly on each of the \(m\) diagonal squares, or on the reverse-diagonal squares, choosing the monotonic order different from \(q\). A tuple with successive horizontal gaps greater than \(t\) must use distinct blocks. Its strict vertical order is then the chosen monotonic order. The resulting measure is a permuton, is in \(\mathcal F_q(t)\), and has entropy \(\log m\). Lower semicontinuity of relative entropy therefore gives a finite attained minimum.

Entropy is nonnegative, with equality only at uniform area measure. If \(t<1/(k-1)\), that measure has a forbidden support tuple, so \(I_q(t)>0\). Otherwise the horizontal gaps cannot fit in the unit interval, and \(I_q(t)=0\). In the discrete model the maximum index difference is \(n-1\), whereas

\[
 (k-1)(\lfloor tn\rfloor+1)>(k-1)tn\ge n
\]

when \(t\ge1/(k-1)\). This proves the claimed finite vacuity.

### Continuity of the entropy minimum

Write \(I(t)=I_q(t)\). Monotonicity follows from the definition. If \(t_j\downarrow t\), take a weakly convergent subsequence of minimizers in \(\mathcal F_q(t_j)\). The support argument above places its limit \(\mu\) in \(\mathcal F_q(t)\), and lower semicontinuity gives

\[
 I(t)\le H(\mu)\le\lim_j I(t_j)\le I(t).
\]

Thus \(I\) is right-continuous.

For left continuity, let \(\mu\) minimize \(I(t)\), and take \(\delta>0\) small enough that \(\delta<(1-\delta)t\). Affinely compress \(\mu\) into the horizontal interval \([\delta,1]\) and a vertical interval of length \(1-\delta\), giving the image weight \(1-\delta\). Add mass \(\delta\) uniformly on the square formed by the prefix \([0,\delta]\) and the complementary vertical interval. Choose that square above the main image if \(q_1\ne k\), and below it if \(q_1=k\). Denote the resulting permuton by \(\mu_\delta\).

Set \(s=(1-\delta)t\). Since the prefix is shorter than \(s\), at most one point of a qualifying support tuple can lie in the prefix square, and such a point must be first. Its vertical value would be the maximum, respectively minimum, incompatible with \(q_1\). Strict vertical comparisons exclude any boundary tie. A tuple entirely in the main image would, by inverse affine rescaling, give a forbidden tuple for \(\mu\). Consequently \(\mu_\delta\in\mathcal F_q(s)\). Direct integration of its two densities yields

\[
 H(\mu_\delta)=(1-\delta)H(\mu)-(1-\delta)\log(1-\delta)-\delta\log\delta.
\]

Thus \(I(t)\le I((1-\delta)t)\le H(\mu_\delta)\to I(t)\), proving left continuity.

### Upper bound

For \(\pi\in S_n\), form the permuton \(\gamma_\pi\) by distributing mass \(1/n\) uniformly on each square

\[
 [(i-1)/n,i/n]\times[(\pi(i)-1)/n,\pi(i)/n],\qquad 1\le i\le n.
\]

Under a uniform random permutation, these permutons satisfy the large-deviation upper bound with speed \(n\) and rate function \(H\); see [Trashorras (2008)](https://doi.org/10.1007/s10959-007-0121-y) and its formulation in [Kenyon–Král'–Radin–Winkler (2020), Theorem 1](https://arxiv.org/pdf/1506.02340#page=6).

If \(\pi\) avoids \(\operatorname{dist}_{\lfloor tn\rfloor}(q)\), then \(\gamma_\pi\in\mathcal F_q(t+1/n)\) when \(t+1/n<1\). Indeed, two support points in rows \(i,j\) whose horizontal gap exceeds \(t+1/n\) must satisfy \(j-i>tn\), since that gap is at most \((j-i+1)/n\). Hence \(j-i\ge\lfloor tn\rfloor+1\). The column indices are distinct for distinct rows, and strict vertical comparisons reflect the order of those indices. A forbidden support tuple would therefore produce a distant occurrence in \(\pi\).

For every sufficiently small fixed \(\varepsilon>0\), all large-\(n\) avoiders consequently lie in the closed set \(\mathcal F_q(t+\varepsilon)\). The upper bound and right continuity give

\[
 \limsup_{n\to\infty}\frac1n
 \log\frac{A(n,\lfloor tn\rfloor,q)}{n!}
 \le -I(t+\varepsilon)\ \longrightarrow\ -I(t).
\]

### Lower bound by exact avoidance

Fix \(0<s<t\), and let \(\mu=f\,dx\,dy\) minimize \(I(s)\). For each \(i\), choose independently a point \((X_i,Y_i)\) from \(\mu\) conditioned on \(X_i\in[(i-1)/n,i/n]\). Its vertical marginal density is

\[
 p_i(y)=n\int_{(i-1)/n}^{i/n} f(x,y)\,dx .
\]

All sampled points lie in \(\operatorname{supp}\mu\) almost surely, and the \(Y_i\) are almost surely distinct. For any allowed index gap \(j-i\ge\lfloor tn\rfloor+1\),

\[
 X_j-X_i\ge (j-i-1)/n\ge \lfloor tn\rfloor/n>s
\]

for all sufficiently large \(n\). Thus the rank permutation of \(Y_1,\ldots,Y_n\) avoids the prescribed distant pattern: an occurrence would give a forbidden support tuple for \(\mu\).

Let \(Q\) be the product law of these \(Y_i\), and \(P\) the product uniform law on \([0,1]^n\). Write \(E\) for the exact avoidance event of their ranks. We have \(Q(E)=1\) and \(P(E)=A(n,\lfloor tn\rfloor,q)/n!\). Relative entropy under the binary partition \((E,E^c)\) gives \(D(Q\Vert P)\ge\log(1/P(E))\). Product additivity and Jensen's inequality give

\[
 D(Q\Vert P)=\sum_{i=1}^n\int_0^1p_i\log p_i
 \le n\int_{[0,1]^2} f\log f=nI(s).
\]

It follows that the lower limit of \(n^{-1}\log P(E)\) is at least \(-I(s)\). Letting \(s\uparrow t\) and applying left continuity proves the matching lower bound and Theorem 1.

## Companion bounds for arbitrary gaps

**Theorem 2.** For each \(q\in S_k\), \(k\ge2\), there exists a constant \(C_q<\infty\) such that for every \(n\ge1\) and \(r\ge0\), with \(m=\min(r+1,n)\),

\[
 \frac{m}{3e}\le A(n,r,q)^{1/n}\le C_q m.
\]

In addition, for \(r=\lfloor tn\rfloor\) and \(0<t<1\),

\[
 \frac{A(n,r,q)}{n!}\ge(\lceil1/t\rceil+1)^{-n}.
\]

**Proof.** Divide the positions into consecutive blocks of length \(m\), with a final shorter block if necessary. Give these blocks disjoint consecutive value intervals in increasing or decreasing order, choosing the monotonic order different from \(q\). Every arrangement within the blocks is an avoider: a legal distant occurrence must use distinct blocks. If the block sizes are \(\ell_1,\ldots,\ell_M\), this gives \(A(n,r,q)\ge\prod_a\ell_a!\), and hence \(A(n,r,q)/n!\ge M^{-n}\), since the multinomial coefficient is at most \(M^n\). When \(r=\lfloor tn\rfloor\), one has \(M\le\lceil1/t\rceil+1\).

For the general root lower bound, instead take \(M=\lceil n/m\rceil\) blocks of sizes as equal as possible. Each size lies between \(\lfloor m/2\rfloor\) and \(m\). Since \(\ell!\ge(\ell/e)^\ell\), the same construction gives \(A^{1/n}\ge\lfloor m/2\rfloor/e\ge m/(3e)\) for \(m\ge2\); the case \(m=1\) is immediate.

For the upper bound split the positions into residue classes modulo \(r+1\), retaining the \(m\) nonempty classes. Within each residue subsequence the classical pattern \(q\) must be avoided, since any choice of its indices has adjacent gaps at least \(r+1\). There are at most \(m^n\) assignments of values to these classes. By the [Marcus–Tardos theorem (2004)](https://doi.org/10.1016/j.jcta.2004.04.002), the number of classical \(q\)-avoiders of length \(\ell\) is at most \(C_q^\ell\), for a constant depending on \(q\) only. Multiplying the class bounds gives \(A(n,r,q)\le(C_qm)^n\).

The fractional lower bound proves the intended nontrivial-pattern case of [Conjecture 7.5 in the 2023 article, p. 123](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p098.pdf#page=26), even without its additional size restriction. The root-order bound also contradicts Conjecture 7.6: for every nontrivial \(q\) and every \(r(n)\to\infty\), the root diverges; for \(r=\lfloor n^u\rfloor\), \(0<u<1\), it has order \(n^u\). If the one-letter pattern is included literally in either statement, it has no avoiders for \(n\ge1\). These elementary companion bounds do not constitute separate novelty claims.

## Related Work

[Dimitrov (2023), Theorem 7.2 and Lemma 7.4](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p098.pdf#page=25) already proves superexponential unnormalised growth for the length-two pattern with fractional gaps and an exponential upper estimate in the range \(n\ge k(r+1)\). His length-two block-cycle bound also directly implies divergence for growing sublinear gaps. The standard permuton large-deviation principle supplies the upper bound in our argument, but a neighborhood of an avoiding permuton need not enforce exact avoidance. The independent row-conditionals and the prefix-square continuity argument supply that missing lower bound. The variational formula characterizes the exponent without requiring a closed-form minimizing density. The fixed-gap results of [Biswas–Shankar–Sivasubramanian (2026)](https://doi.org/10.37236/15088), [Van Nimwegen (2025)](https://arxiv.org/abs/2511.20967), and [He (2026)](https://doi.org/10.5281/zenodo.25121284) concern other questions about distant patterns; in particular Conjectures 8.1 and 8.4 of Dimitrov are distinct from the varying-gap problem addressed here.

## AI Usage

OpenAI Dot developed the entropy argument, the exact finite-avoidance construction, and the companion bounds, and prepared the exposition.

## AI Reviewers

A separate OpenAI researcher independently checked the original preprint and journal statements, the support and entropy arguments, the discrete gap conditions, the companion bounds, and scoped prior work. No human peer review or formal proof-assistant verification is claimed.
