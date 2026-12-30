# The supremum of a heavy-tailed moving average with absolutely summable coefficients (2000)

## Question and setup

[Mikosch and Samorodnitsky (2000), Remark 1.1, pp. 1027–1028](https://doi.org/10.1214/aoap/1019487517) ask whether the factor \(|j|\) in condition (1.5) can be removed from Theorem 2.1, in particular allowing causal FARIMA filters with negative fractional parameter. The theorem concerns the maximum of the partial sums of a stationary two-sided linear process with independent centered regularly varying innovations and a fixed negative drift. It assumes the weighted coefficient sum \(\sum_j|j\varphi_j|<\infty\). We prove the precise limit under ordinary absolute summability \(\sum_j|\varphi_j|<\infty\). See [the printed question](https://scispace.com/pdf/the-supremum-of-a-negative-drift-random-walk-with-dependent-3n7luuo3sq.pdf#page=3) and [its continuation](https://pure.rug.nl/ws/portalfiles/portal/72260825/2667328.pdf#page=6).

## 1. Statement

Let \(\mu>0\) and let \((\varepsilon_j)_{j\in\mathbb Z}\) be independent identically distributed real random variables with \(E\varepsilon_0=0\). Write \(P\) and \(E\) for probability and expectation. Assume
\[
 F_*(u)=P(|\varepsilon_0|>u)=u^{-\alpha}L(u),\qquad \alpha>1,
\]
where \(L\) is positive and slowly varying at infinity, meaning \(L(cu)/L(u)\to1\) for every fixed \(c>0\). Assume the tail balance
\[
 \frac{P(\varepsilon_0>u)}{F_*(u)}\to p,\qquad
 \frac{P(\varepsilon_0<-u)}{F_*(u)}\to q=1-p
 \qquad(u\to\infty),
\]
with \(0\le p\le1\). The source uses \(p>0\); the case \(p=0\) is obtained by simultaneously reversing the signs of the innovations and the filter coefficients, leaving the linear process unchanged. Since \(\alpha>1\), \(E|\varepsilon_0|<\infty\). For any real two-sided absolutely summable sequence \(\varphi=(\varphi_j)_{j\in\mathbb Z}\), write \(\|\varphi\|_1=\sum_j|\varphi_j|\) and define
\[
 Z_n^\varphi=\sum_{k\in\mathbb Z}\varphi_k\varepsilon_{n-k},\qquad
 S_n(\varphi,\mu)=\sum_{t=1}^nZ_t^\varphi-\mu n,\qquad
 M(\varphi,\mu)=\sup_{n\ge0}S_n(\varphi,\mu),
\]
with \(S_0=0\). Here and below a two-sided sum is over all integer indices. Each series converges absolutely almost surely because its expected absolute sum is at most \(\|\varphi\|_1 E|\varepsilon_0|<\infty\); one can take the intersection of these probability-one events over all integer \(n\). The process \(Z^\varphi\) is a measurable shift-equivariant function of an iid two-sided sequence, hence stationary and ergodic, and has mean zero. The ergodic theorem gives \(S_n/n\to-\mu\) almost surely; in particular \(M(\varphi,\mu)\) is finite almost surely.

Write the two one-sided prefix extrema
\[
 m_+(\varphi)=\sup_{r\in\mathbb Z}\sum_{k\le r}\varphi_k,\qquad
 m_-(\varphi)=\sup_{r\in\mathbb Z}\sum_{k\le r}(-\varphi_k).
\]
Both are finite and nonnegative since the prefixes approach zero as \(r\to-\infty\).

**Theorem.** Under ordinary absolute summability \(\|\varphi\|_1<\infty\),
\[
 \lim_{u\to\infty}\frac{P(M(\varphi,\mu)>u)}{u F_*(u)}
 =\frac{p\,m_+(\varphi)^\alpha+q\,m_-(\varphi)^\alpha}{(\alpha-1)\mu}.
\tag{A}
\]
If the numerator is zero the conclusion is the little-oh estimate \(P(M>u)=o(uF_*(u))\), not an asymptotic equivalence with zero. This is precisely Eq. (1.12) of the source in its first, innovation-tail normalization. The equivalent form normalizing by \(uP(Z_0^\varphi-\mu>u)\) applies when the corresponding right-tail coefficient is positive (see source Lemma A.3 and §5 below). The pure zero filter is allowed and gives zero.

The key step is to bound the maximum of the error caused by truncating the coefficient sequence. The absolute error has a small mean per step. We absorb this mean into a small additional drift, then control all times simultaneously using a tail bound for weighted sums of independent innovations. The exact finite-filter theorem then supplies the limit.

## 2. A weighted heavy-tail bound

We first give the estimate needed for truncation, including its uniformity over arbitrarily many independent summands.

Let \(W_i\), indexed by a finite or countable set \(I\), be iid nonnegative random variables with regularly varying tail \(F_*(u)\) of index \(-\alpha\), \(\alpha>1\). Let \(W\) have the common law of the \(W_i\). Put \(m=EW\) and fix a real \(\rho\) with \(1<\rho<\min(2,\alpha)\); then \(EW^\rho<\infty\). For a real array \(a_i\in[0,1]\) with \(\sum_i a_i\le n\), \(n\ge1\) integral, the weighted sum is finite almost surely and integrable, by Tonelli. Let \(c>0\) be fixed and let \(K>0\) be any fixed real exponent.

**Lemma 1.** There are constants \(C<\infty,y_0<\infty\), depending on the law of \(W\), \(\rho,c,K\), and not on \(n\), the index set, the weights, or the threshold \(y\), such that for every \(y\ge\max(cn,y_0)\),
\[
 P\left(\sum_i a_i(W_i-m)>y\right)
 \le C n F_*(y)+ C(n/y^\rho)^K.
\tag{B}
\]

*Proof.* Choose a small \(\xi\in(0,\alpha-1)\), so \(\alpha-\xi>1\). Put the cutoff \(z=y/(2K)\) (if \(K>0\) is small this cutoff may exceed \(y\), which causes no issue). For sufficiently large \(y\), Potter's bound for regularly varying tails gives, uniformly in \(0<a_i\le1\),
\[
 P(a_iW_i>z)=F_*(y/(2K a_i))
 \le C_1 a_i^{\alpha-\xi} F_*(y).
\tag{C}
\]
Indeed first compare \(F_*(z/a_i)\) to \(F_*(z)\) uniformly over \(1/a_i\ge1\), since \(z\to\infty\), then use regular variation at the fixed scaling \(1/(2K)\). A zero weight contributes zero. Summing and using \(a_i^{\alpha-\xi}\le a_i\) proves
\[
 P(\exists i:\ a_iW_i>z)\le C_1 n F_*(y).
\]

On the complementary event, the variables \(T_i=a_i W_i1_{\{a_iW_i\le z\}}\) coincide with the untruncated \(a_iW_i\). Also \(ET_i\le a_i m\), so the probability of interest on this complementary event is at most \(P(\sum_i (T_i-ET_i)>y)\). For \(h>0\),
\[
 \log E e^{hT_i} -hET_i
 \le C_\rho h^\rho e^{hz} ET_i^\rho .
\]
To see this, write \(E e^{hT_i}=1+hET_i+E(e^{hT_i}-1-hT_i)\), use \(\log(1+b)\le b\) for \(b\ge0\), and use the elementary inequality \(e^v-1-v\le C_\rho v^\rho e^v\) for \(v\ge0\), \(1<\rho\le2\). The latter holds with a uniform constant by the Taylor bound for \(v\le1\) and direct domination for \(v\ge1\). Since \(0\le T_i\le z\) and \(\sum_i ET_i^\rho\le EW^\rho\sum_i a_i^\rho\le n EW^\rho\), independence gives
\[
 E \exp\left(h\sum_i(T_i-ET_i)\right)
 \le \exp(C_2 h^\rho e^{hz} n).
\]
For countably infinite \(I\) this follows by applying the bound to finite partial sums and using Fatou; those sums converge almost surely, since the nonnegative \(T_i\) have a finite total expectation.

Put \(Q=y^\rho/n\) and choose \(h=K\log Q/y\). For \(y\ge cn\), \(Q\ge c y^{\rho-1}\), which tends uniformly to infinity as \(y\to\infty\); therefore \(h>0\) for all sufficiently large \(y\). With the specified cutoff \(z=y/(2K)\), we have \(hz=\frac12\log Q\). Consequently
\[
 C_2 h^\rho e^{hz} n
 = C_2 K^\rho(\log Q)^\rho Q^{-1/2}\to0
\]
uniformly as \(y\to\infty\), \(y\ge cn\). It is at most one for sufficiently large \(y\). Exponential Markov therefore gives
\[
 P\left(\sum_i (T_i-ET_i)>y\right)
 \le \exp(1-hy)=eQ^{-K}.
\]
Together with (C) this gives (B). This is the classical large-jump versus truncated exponential-moment method of Fuk and Nagaev (1971), used here to get a uniform bound when the number of weights is arbitrary, or countably infinite. No new general large-deviation principle is claimed. \(\square\)

## 3. Uniform control of the infinite-time filter remainder

Let \(\psi=(\psi_j)_{j\in\mathbb Z}\) be any real absolutely summable sequence (the error filter) and \(B=\|\psi\|_1\). Fix \(\delta>0\), and suppose \(B_\delta=\min(1,\delta/(4E|\varepsilon_0|))\) and \(0<B\le B_\delta\); the case \(B=0\) is trivial. The denominator is positive because an innovation with a nontrivial regularly varying tail is not almost surely zero.

Put \(R_n=\sum_{t=1}^n\sum_j\psi_j\varepsilon_{t-j}\) and \(R_0=0\). We prove that for any fixed \(\xi\in(0,\alpha-1)\),
\[
 \limsup_{x\to\infty}
 \frac{P(\sup_{n\ge0}(|R_n|-\delta n)>x)}
      {x F_*(x)}
 \le C_\delta B^{\alpha-\xi},
\tag{D}
\]
with \(C_\delta\) independent of the filter \(\psi\) (for \(B\le B_\delta\)). In fact a uniform finite-threshold bound with a smaller-order polynomial remainder holds.

The crucial simple majorant is
\[
 |R_n|\le A_n:=\sum_{t=1}^n\sum_j|\psi_j|\,|\varepsilon_{t-j}|.
\]
It is nondecreasing in \(n\), finite almost surely for each \(n\), and \(EA_n=nB E|\varepsilon_0|\). For \(N=2^k\), \(k=0,1,\ldots\), if any \(N\le n<2N\) has \(|R_n|-\delta n>x\), then \(A_{2N}>x+\delta N\). By the smallness of \(B\),
\[
 EA_{2N}=2NB E|\varepsilon_0|\le\delta N/2.
\]
Write \(W_i=|\varepsilon_i|\), \(i\in\mathbb Z\), and
\[
 w_{N,i}=\frac{1}{B}\sum_{t=1}^{2N}|\psi_{t-i}|.
\]
Then \(0\le w_{N,i}\le1\) since any \(2N\) shifted coefficients form a subset of the full absolute filter; by Tonelli \(\sum_i w_{N,i}=2N\). Also \(A_{2N}/B=\sum_i w_{N,i}W_i\). The event \(A_{2N}>x+\delta N\) implies
\[
 \sum_i w_{N,i}(W_i-EW_i)>(x+\delta N/2)/B=:y_N.
\]
As \(B\le1\), \(y_N\ge\delta (2N)/4\). Lemma 1 thus applies uniformly, with \(c=\delta/4,\ n=2N\), once \(x\) is sufficiently large, independently of \(N\) and \(B\). Choose \(K>(\alpha-1)/(\rho-1)\). Taking the union over dyadic blocks gives
\[
\begin{split}
 P(\sup_{n\ge0}(|R_n|-\delta n)>x)
 &\le C\sum_{N=1,2,4,\dots}N F_*\big((x+\delta N/2)/B\big)\\
 &\quad + C B^{\rho K}
  \sum_{N=1,2,4,\dots}\frac{N^K}{(x+\delta N/2)^{\rho K}} .
\end{split}
\tag{E}
\]
The strict inequality in the maximum excludes \(n=0\) for \(x>0\).

For every large \(x\), all the arguments \(x+\delta N/2\) lie above the uniform threshold for Potter's bound, and \(1/B\ge1\). It follows that
\[
 F_*\big((x+\delta N/2)/B\big)
 \le C_3 B^{\alpha-\xi}F_*(x+\delta N/2).
\]
For dyadic \(N\le x\), monotonicity of the tail and \(\sum_{N\le x}N\le2x\) give \(\sum_{N\le x}N F_*(x+\delta N/2)\le2x F_*(x)\). For \(N>x\), Potter's bound gives
\[
 F_*(x+\delta N/2)/F_*(x)
 \le C_4 ((x+\delta N/2)/x)^{-\alpha+\xi}
 \le C_{4,\delta}(N/x)^{-\alpha+\xi}.
\]
Since \(\alpha-\xi>1\), \(\sum_{N>x}N(N/x)^{-\alpha+\xi}=O(x)\) by the geometric series over dyadic \(N\). Thus the first sum in (E) is at most \(C_\delta B^{\alpha-\xi} xF_*(x)\).

For the second sum in (E), the dyadic terms with \(N\le x\) sum to at most \(x^{-\rho K} O(x^K)\), and those with \(N>x\) sum to at most \(C_\delta\sum_{N>x}N^{-K(\rho-1)}=O_\delta(x^{-K(\rho-1)})\), since \(K(\rho-1)>0\). We have proved the uniform estimate
\[
 P(\sup_{n\ge0}(|R_n|-\delta n)>x)
 \le C_\delta B^{\alpha-\xi} x F_*(x)
       + C_\delta B^{\rho K}x^{-K(\rho-1)} .
\tag{F}
\]
The constants here may depend on the fixed auxiliary \(\rho,\xi,K\), which are chosen from the innovation tail and not the filter. The second term divided by \(xF_*(x)\) tends to zero, uniformly in \(0<B\le B_\delta\), since \(K(\rho-1)>\alpha-1\) and \(F_*(x)=x^{-\alpha}L(x)\) with \(L\) positive slowly varying. This proves (D).

In particular, the tail contribution on the original asymptotic scale tends to zero with the \(\ell^1\) norm of the omitted coefficients, without any weighted \(\sum |j\psi_j|\) assumption.

## 4. Closing the full original question

For an integer \(J\ge1\), let \(\varphi^{[J]}_j=\varphi_j1_{\{|j|\le J\}}\) and \(\psi^{[J]}=\varphi-\varphi^{[J]}\), so \(B_J=\|\psi^{[J]}\|_1\to0\). Use \(R^{[J]}_n\) for the corresponding error partial sum. The exact finite-filter theorem of Mikosch–Samorodnitsky (their Theorem 2.1, Eq. 1.12) applies to \(\varphi^{[J]}\) because its weighted coefficient sum is finite. Specifically, for any \(\lambda>0\),
\[
 \lim_{u\to\infty}\frac{P(M(\varphi^{[J]},\lambda)>u)}{uF_*(u)}
 = \frac{m_J}{(\alpha-1)\lambda},\qquad
 m_J=p\,m_+(\varphi^{[J]})^\alpha+q\,m_-(\varphi^{[J]})^\alpha.
\tag{G}
\]
The source also gives the zero-factor convention (Section 2.2); if the truncated filter is identically zero the left side is zero directly. The case \(p=0\) follows from the original \(p>0\) theorem after a simultaneous sign flip of innovation and filter.

For any \(r\in\mathbb Z\), the absolute difference of the original and truncated prefixes is at most \(B_J\), and the same for the negatives. Taking suprema shows
\[
 |m_\pm(\varphi^{[J]})-m_\pm(\varphi)|\le B_J.
\]
Consequently \(m_J\to m_\infty:=p\,m_+(\varphi)^\alpha+q\,m_-(\varphi)^\alpha\).

Fix \(0<\delta<\mu\) and \(0<\eta<1\). Let \(J\) be sufficiently large that \(B_J\le B_\delta\), and put \(D_J(u)=P(\sup_{n\ge0}(|R^{[J]}_n|-\delta n)>\eta u)\). On the complementary event we have for all \(n\) the two deterministic inequalities
\[
 S_n(\varphi^{[J]},\mu+\delta)-\eta u
 \le S_n(\varphi,\mu)
 \le S_n(\varphi^{[J]},\mu-\delta)+\eta u.
\]
They follow by substituting the definition of the error partial sum and the uniform bound \(|R^{[J]}_n|\le\eta u+\delta n\). Taking suprema yields both probability bounds
\[
\begin{split}
 P(M(\varphi^{[J]},\mu+\delta)>(1+\eta)u)-D_J(u)
 &\le P(M(\varphi,\mu)>u)\\
 &\le P(M(\varphi^{[J]},\mu-\delta)>(1-\eta)u)+D_J(u).
\end{split}
\tag{H}
\]
No independence between the truncated process and remainder is required.

For each fixed \(J,\delta,\eta\), regular variation and (D) give
\[
 \limsup_{u\to\infty}\frac{D_J(u)}{uF_*(u)}
 \le C_\delta B_J^{\alpha-\xi}\eta^{1-\alpha}.
\]
Indeed \((\eta u) F_*(\eta u)/(uF_*(u))\to\eta^{1-\alpha}\). Similarly (G) evaluated at \((1\pm\eta)u\) gives the original-scale limit \(m_J(1\pm\eta)^{1-\alpha}/[(\alpha-1)(\mu\pm\delta)]\). Thus, dividing (H) by \(uF_*(u)\), then taking lower and upper limits as \(u\to\infty\), and only then \(J\to\infty\), yields
\[
 \frac{m_\infty(1+\eta)^{1-\alpha}}{(\alpha-1)(\mu+\delta)}
 \le \liminf_{u\to\infty}\frac{P(M(\varphi,\mu)>u)}{uF_*(u)}
 \le \limsup_{u\to\infty}\frac{P(M(\varphi,\mu)>u)}{uF_*(u)}
 \le \frac{m_\infty(1-\eta)^{1-\alpha}}{(\alpha-1)(\mu-\delta)}.
\]
The remainder vanishes because \(B_J^{\alpha-\xi}\to0\) at fixed positive \(\delta,\eta\). Letting \(\eta\downarrow0,\delta\downarrow0\) gives (A), including if \(m_\infty=0\). All orders of limits are explicit. This removes the additional \(|j|\) in source condition (1.5) for every absolutely summable two-sided real filter.

## 5. Marginal normalization and the requested FARIMA family

The one-point tail result already proved in the source's Appendix, Lemma A.3, gives
\[
 \frac{P(Z_0^\varphi-\mu>u)}{F_*(u)}
 \longrightarrow c_\varphi
 =p\sum_{j:\varphi_j>0}|\varphi_j|^\alpha
   +q\sum_{j:\varphi_j<0}|\varphi_j|^\alpha .
\]
Its sufficient coefficient conditions (square summability for \(\alpha>2\), and an exponent \(\alpha-\zeta\) for some sufficiently small \(\zeta>0\) when \(\alpha\le2\)) are satisfied by absolute summability, since one can choose \(1<\alpha-\zeta<\alpha\). Constant drift does not affect a positive tail limit on the regularly varying scale. If \(c_\varphi>0\), (A) equivalently gives the source's marginal-tail-normalized ratio \(m_\infty/[(\alpha-1)\mu c_\varphi]\). If \(c_\varphi=0\), use the innovation-tail normalization (A); it does not assert a ratio with a zero marginal coefficient. This preserves the exact original zero-constant interpretation.

For the specified causal fractional ARIMA family with \(-1/2<d<0\), write \(\beta=-d\in(0,1/2)\). The coefficient generating series is
\[
 \sum_{j\ge0}\varphi_j z^j =(1-z)^\beta A(z)
\]
where \(A(z)\) is the absolutely summable causal ARMA filter (analytic in a disk of radius greater than one under the standard causal AR condition). The binomial coefficients of \((1-z)^\beta\) satisfy
\[
 |[z^j](1-z)^\beta|
 = \frac{\beta\,\Gamma(j-\beta)}{\Gamma(1-\beta)\Gamma(j+1)}
 \asymp j^{-1-\beta},\qquad j\ge1.
\]
This follows from the binomial expansion and the gamma ratio asymptotic; the constant coefficient is one. Hence the fractional factor is absolutely summable, and its convolution with the causal ARMA filter is absolutely summable. Theorem (A) applies to the whole specified negative-\(d\) family without any finite-variance assumption on the innovations.

For illustration, in the pure fractional difference model \(A(z)=1\) the coefficients after the zeroth have negative sign, and the cumulative coefficients
\[
 \sum_{j=0}^n\varphi_j = [z^n](1-z)^{\beta-1}
 =\frac{\Gamma(n+1-\beta)}{\Gamma(1-\beta)\Gamma(n+1)}
\]
are positive, decrease from one and tend to zero. Thus \(m_+=1,m_-=0\) and (A) has constant \(p/[(\alpha-1)\mu]\). Yet the weighted coefficient sum \(\sum_j|j\varphi_j|\) diverges because \(|j\varphi_j|\asymp j^{-\beta}\) and \(\beta<1\). This explicit family illustrates the genuine gap removed by the theorem. No new count for this special case, which the original Remark names as motivation for the same question.


## Related work and scope

The exact finite-filter asymptotic and its constant are due to Mikosch and Samorodnitsky (2000), Theorem 2.1, Eq. (1.12). The one-point tail normalization is their Lemma A.3. We use both directly. Their Remark 1.1 asks about removing the extra coefficient weight; the proof above uses the classical large-jump and truncated exponential-moment method of Fuk and Nagaev, rather than a new independent-variable large-deviation principle.

Samorodnitsky's subsequent [2002 MaPhySto lecture notes, §5.3, pp. 61–63, Eq. (5.45)](https://www.maphysto.dk/publications/MPS-LN/2002/12.pdf#page=63) already give the same asymptotic as a heuristic prediction for absolutely summable coefficients and explicitly distinguish it from the rigorous result under stronger summability assumptions in the 2000 paper. Thus both the predicted constant and the proposed relaxation are earlier work; the contribution here is the rigorous passage to ordinary absolute summability.

A close antecedent is Hult and Samorodnitsky (2010), Theorem 7.1, which provides the corresponding exact supremum constant for random-filter linear processes under additional approximation hypotheses. In arXiv:0908.2913, p. 25, condition (7.2) requires control of the centered observed-process truncations for all filter cutoff indices. Proposition 6.2 establishes the finite-filter case, not the needed estimate for every absolutely summable infinite filter. Theorem 4.9 of Mikosch and Wintenberger (2015 preprint, 2016 journal publication) likewise gives a general conditional supremum theorem using their maximal small-values condition (4.4) and anti-clustering. Page 13 of arXiv:1509.00253v1 identifies the recovery of Mikosch and Samorodnitsky's results from the spectral tail process; Section 5.6 gives a related late-time dyadic bound. Neither stated theorem supplies the unconditional coefficient relaxation without checking its additional hypotheses. The direct remainder bound above handles arbitrary absolutely summable, signed, two-sided coefficients on the original asymptotic scale, including the zero-sum fractional-difference filter.

Wang and Samorodnitsky (2025 preprint, 2026 journal publication) study clustering of large deviations for sample sums; condition (3) on p. 2 of arXiv:2506.10256v1 requires an invertible summed coefficient matrix. In particular it excludes the pure fractional-difference filter, for which the coefficient sum is zero. This is a different question from the entire maximum at fixed drift. The 2024 book of Mikosch and Wintenberger is closely related; the relevant full chapters were not accessible during the priority check. No earlier theorem explicitly proving the entire removal of the extra weight was identified in the sources checked, but we make no absolute firstness claim. The 1998 technical report is an antecedent of the 2000 paper; the exact text of its relevant passage was not obtained. The earliest verified statement of the open question is the printed Remark 1.1 (2000). We do not address Remark 1.3, which asks about extending the result beyond regularly varying innovations to general subexponential laws.

## References

- [Mikosch and Samorodnitsky (2000), The supremum of a negative drift random walk with dependent heavy-tailed steps](https://doi.org/10.1214/aoap/1019487517).
- [Samorodnitsky (2002), Long Range Dependence, Heavy Tails and Rare Events](https://www.maphysto.dk/publications/MPS-LN/2002/12.pdf), MaPhySto Lecture Notes MPS-LN 2002-12.
- [Fuk and Nagaev (1971), Probability inequalities for sums of independent random variables](https://doi.org/10.1137/1116071).
- [Hult and Samorodnitsky (2010), Large deviations for point processes based on stationary sequences with heavy tails](https://doi.org/10.1239/jap/1269610814); [arXiv:0908.2913](https://arxiv.org/abs/0908.2913).
- [Mikosch and Wintenberger (2015/2016), A large deviations approach to limit theory for heavy-tailed time series](https://doi.org/10.1007/s00440-015-0654-4); [arXiv:1509.00253v1](https://arxiv.org/abs/1509.00253v1).
- [Wang and Samorodnitsky (2025/2026), Clustering of large deviations events in heavy-tailed moving average processes: The catastrophe principle in the short-memory case](https://doi.org/10.1016/j.spa.2025.104850); [arXiv:2506.10256v1](https://arxiv.org/abs/2506.10256v1).
- [Mikosch and Wintenberger (2024), Extreme Value Theory for Time Series: Models with Power-Law Tails](https://doi.org/10.1007/978-3-031-59156-3).

## AI Usage

OpenAI Dot developed the coefficient-remainder estimate, the comparison argument, and the manuscript.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the argument, source formulation, and related work. No formal proof-assistant verification or human review is claimed.
