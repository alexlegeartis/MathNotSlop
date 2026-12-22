# The fixed point for Pólya urns with random immigration (2016)

## Original question

For \(w>0\), let \(B_w\sim\operatorname{Beta}(w,1)\). Let \(\psi=(\psi_k)_{k\ge1}\) be any probability law on positive integers. For a strictly positive \(X\) with finite moments \(m_k=E X^k\) for each occupied \(k\), let \(X^{(k)}\) have law \(x^k\,dP_X(x)/m_k\), and \(X^{(\psi)}\) be the mixture of these laws with weights \(\psi_k\). Equation (2.3) is \(X\overset d=B_w X^{(\psi)}\), where the factors on the right are independent. The equation is scale-equivariant, and strictly positive solutions exclude the undefined all-zero law.

A nonnegative fixed point other than the undefined all-zero law has no atom at zero: each occupied positive power tilt removes it, and \(B_w>0\) almost surely.

> Are solutions to the distributional fixed point equation (2.3) unique up to scaling?
>
> [Peköz, Röllin and Ross, Question 3.1, p. 7 (2016 preprint)](https://arxiv.org/pdf/1607.03211v1#page=7).

Remark 2.3 on the same page also leaves existence for every prescribed \(w,\psi\) open.

## Uniqueness up to scale

**Theorem 1.** For every \(w>0\) and mixing law \(\psi\), any two positive solutions differ only by a deterministic scale factor.

Pass to logarithms, writing \(\mu\) for the law of \(Y=\log X\), \(\mu_k(dy)=e^{ky}\mu(dy)/m_k\), and \(\rho=\sum_k\psi_k\mu_k\). Since \(-\log B_w\sim\operatorname{Exp}(w)\), the equation reads \(Y\overset d=Y_\rho-E_w\) with independent factors. Its density therefore is
\[
f(y)=w\int_{(y,\infty)}e^{-w(z-y)}\,\rho(dz).
\]
The right endpoint \(r=\sup\operatorname{supp}\mu\in\mathbb R\cup\{\infty\}\) is also that of \(\rho\): each nonzero tilt is equivalent to \(\mu\) on \(\mathbb R\). The formula shows \(f>0\) on \(I=(-\infty,r)\), \(f=0\) above \(r\), and \(\mu,\rho\) are atomless. For each compact subset \(J\subset I\) choose \(b>\sup J\) with \(c=\mu([b,\infty))>0\); then \(m_k\ge c e^{kb}\), yielding locally uniform convergence of the smooth tilt sum \(\sum \psi_k e^{ky}/m_k\). The density \(\rho\) equals \(f\) times this tilt sum. The integral formula first gives continuity by atomlessness and dominated convergence, then \(f'=w(f-d\rho/dy)\) on \(I\) with \(\int_I|f'|\le2w\). It follows that \(f\) has finite limits at endpoints. At infinite endpoints the limit is zero by integrability; if \(r<\infty\), \(f(y)\le w\rho((y,r])\to0\) by atomlessness. In particular no hidden boundary mass remains, even if the radius of the UL series is finite and its endpoint value exists.

For any bounded C¹ function \(h:I\to\mathbb R\) whose derivative is bounded on one side, integration by parts on compact subintervals gives, in the limit,
\[
\int h'\,d\mu=w\left[\int h\,d\rho-\int h\,d\mu\right].
\]
The right side is finite by boundedness and \(\int|f'|<\infty\); endpoint terms vanish. The negative part of \(h'\) is integrable if \(h'\) is bounded below, or the positive part if \(h'\) is bounded above. Hence the other part is also integrable by exhausting \(I\), and the displayed identity is an ordinary finite integral, not a difference of infinities.

Let \(\nu\) be another solution's log law, with tilted laws \(\nu_k\) and its own possibly different right endpoint. The increasing quantile transport \(T=F_\nu^{-1}\circ F_\mu\) maps the open support of \(\mu\) onto that of \(\nu\), is C¹, and satisfies \(T'>0\), by their positive continuous densities. Put \(D(y)=T(y)-y\), \(h(y)=a(D(y))\) for \(a=\tanh\), and \(\widetilde h(T(y))=h(y)\). These tests are bounded C¹ and
\[
h'=a'(D)(T'-1)\ge-1,\qquad
\widetilde h'(T)=a'(D)(1-1/T')\le1 .
\]
Use the two integration-by-parts identities and subtract the one for \(\mu\) from that for \(\nu\). The ordinary expectation terms cancel by transport, giving
\[
-\mathbb E_\mu\!\left[a'(D)\frac{(T'-1)^2}{T'}\right]
=w\sum_k\psi_k\left(\mathbb E_{\nu_k}\widetilde h-\mathbb E_{\mu_k}h\right).
\]
All sums are absolutely convergent since the tests are bounded and \(\sum\psi_k=1\). Under \(T^{-1}\), the law \(\nu_k\) has relative density \(c_k e^{kD}\) with respect to \(\mu_k\), where \(c_k=m_{k,\mu}/m_{k,\nu}\) and this density integrates to \(1\). Since \(a(D)\) and \(e^{kD}\) are both increasing functions of the scalar \(D\),
\[
\mathbb E_{\nu_k}\widetilde h-\mathbb E_{\mu_k}h
 =c_k\,\operatorname{Cov}_{\mu_k}\bigl(a(D),e^{kD}\bigr)\ge0
\]
by the two-independent-copies covariance identity (bounded \(a\), integrable \(e^{kD}\)). Thus both sides of the preceding identity vanish. Since \(a'(d)>0\) for all finite \(d\), \(T'=1\) \(\mu\)-almost everywhere, hence everywhere on the open support by continuity and positive density. It follows that \(T(y)=y+c\), so the two original laws differ only by a scale factor.

## Existence for every mixing law

**Theorem 2.** For every \(w>0\) and probability \(\psi\) on the positive integers, the equation has a positive solution with all moments finite.

First take a finite nonempty positive support \(S\) of \(\psi\), and put \(r=\min S\). For \(b=(b_k)_{k\in S}\) set
\[
U_b(y)=w\sum_{k\in S}e^{b_k+ky}/k,\qquad
Z(b)=\int_{\mathbb R}e^{wy-U_b(y)}\,dy,\qquad
\Phi(b)=\log Z(b)+w\sum_{k\in S}\psi_k b_k/k.
\]
Use the gauge \(b_r=0\). For each \(k\), omitting all other positive terms in \(U_b\) and translating \(y\) by \(b_k/k\) gives \(\log Z(b)\le C_k-wb_k/k\) with \(C_k=\log\int e^{wy-(w/k)e^{ky}}\,dy<\infty\). Thus
\[
\Phi(b)\le\max_{k\in S}C_k-
w\min_{k\in S}\psi_k\,\bigl(\max_{k\in S}b_k/k-\min_{k\in S}b_k/k\bigr).
\]
On the gauge subspace unbounded \(\|b\|\) implies unbounded range because \(b_r=0\). The continuous function \(\Phi\) therefore attains a maximum. Local dominated differentiation is justified by any term in \(U_b\) bounded uniformly below on compact \(b\)-sets; that exponential-of-exponential tail controls all finitely many differentiated factors at \(+\infty\), and \(e^{wy}\) controls \(-\infty\). Let \(Y\) have log density \(Z(b)^{-1}e^{wy-U_b(y)}\) at a maximizer. The first-order condition is \(e^{b_k}E e^{kY}=\psi_k\) for \(k\ne r\) in \(S\). Also \(\Phi(b+(kc)_{k\in S})=\Phi(b)\): the change in \(\log Z\) is \(-wc\), the linear term adds \(wc\). The remaining derivative therefore vanishes too, including the singleton case. The score satisfies \(f'=w(f-\sum\psi_k f_k)\) with \(f_k=e^{ky}f/E e^{kY}\). Integrating \((e^{-wy}f(y))'\) from \(y\) to \(+\infty\) (upper endpoint term is zero since \(U_b\to\infty\)) proves exactly the exponential-convolution formula in Theorem 1. This gives a finite-support solution without importing the UL characterization.

For arbitrary \(\psi\), let \(\psi^{(N)}\) be its normalization on \(k\le N\), for \(N\ge r=\min\operatorname{supp}\psi\). Take the finite solution for this law and rescale it to \(E X_N^r=1\), which preserves the fixed point. Then \(m_{N,k}=E X_N^k\ge1\) whenever \(k\ge r\) by Jensen. In this normalized scale its density equals
\[
C_N x^{w-1}\exp\left(-w\sum_{k\le N}
     \frac{\psi^{(N)}_k x^k}{k m_{N,k}}\right),\qquad x>0.
\]
On \(0<x\le1/2\), the nonnegative exponent's absolute value is at most \((w/r)\,2^{-r}\), so integration gives \(C_N\le w2^w\exp(w2^{-r}/r)\). Everywhere the \(r\)-term gives exponent at most \(-w\psi_r x^r/r\), since \(\psi_r^{(N)}\ge\psi_r\). Consequently the densities are dominated by a common multiple of \(x^{w-1}e^{-w\psi_r x^r/r}\), which makes the laws tight on \((0,\infty)\) and all their fixed positive moments uniformly integrable. Any weak subsequential limit \(X\) is positive and satisfies \(E X_N^k\to E X^k\) along the subsequence for every fixed \(k\), with \(E X^r=1\). In the finite equation test against a bounded continuous \(\ell\). For each fixed \(k\), \(E[X_N^k \ell(B_w X_N)]/E X_N^k\) converges to the corresponding ratio for \(X\) by moment uniform integrability and continuity of \(x\mapsto E\ell(B_w x)\). The tails of the mixtures are bounded uniformly by \(\|\ell\|_\infty\sum_{k>L}\psi^{(N)}_k\le\|\ell\|_\infty\psi([L+1,\infty))/\psi_r\). Therefore the fixed-point identity passes to \(X\), proving existence. The normalized limit is unique by Theorem 1, so the entire sequence of finite-support solutions converges weakly and in moments.

## Consequences for the urn limit

For Question 3.3, if two UL laws satisfy \(a_k E X^k=\widetilde a_k E\widetilde X^k\) for every \(k\), the common sequence is their tilt-mixing law by Proposition 2.2. Theorem 1 forces them to be scaled versions, hence the answer is no. In particular the coefficient sequence is unique once the normalization is chosen.

For Conjecture 3.2 take integer \(w\ge1\), a UL law \(Z\), and set \(\pi_k=a_{k+1}E Z^{k+1}\) for \(k\ge0\). Under the exact original Theorem 1.3 hypotheses (either all moments of \(\tau\sim\pi\) finite, or \(\Pr(\tau>n)\ge C n^{-(1-\varepsilon)}\) eventually with \(\varepsilon,C>0\), and positive mean \(\mu\in(0,\infty]\)), the limiting urn law with initially one black ball is known by their theorem to solve (2.3) for \(\psi_{k}=\pi_{k-1}\). The original \(Z\) also solves it. Theorem 1 gives the claimed equality in law up to scale, and Theorem 1.2/1.3 identifies \(\theta=m_1(1,w,\pi)/E Z\). The limiting distribution follows exactly as written under these stated conditions. This does not claim urn convergence for arbitrary immigration distributions outside their theorem; the fixed point itself exists for every \(\psi\) without restriction.

## Related Work

[Pakes and Navarro (2007), Theorem 3.1](https://doi.org/10.1111/j.1467-842X.2007.00468.x) characterize beta scaling with a prescribed weighting function, an input to Proposition 2.2 of the original work. For a single occupied power, the generalized gamma characterization goes back to Pakes and Khattree (1992), Theorem 5.1; see [Peköz, Röllin and Ross (2016), Remark 1.15](https://arxiv.org/pdf/1309.4183#page=9). [Johnson and Peköz (2022)](https://doi.org/10.1016/j.spa.2022.06.012) apply single-power transformations to concentration. Here, in contrast, every term in the weighting function is normalized by an unknown moment, and the support of the mixing law may be infinite.

## AI Usage

OpenAI Dot developed the uniqueness argument from log-quantile transport and bounded displacement tests, and constructed solutions through a finite-dimensional variational problem and uniform moment bounds.

## AI Reviewers

A separate OpenAI Dot research agent checked the endpoint integration and transport comparison, the coercive existence argument, the moment bounds and the scope of the urn inversion.
