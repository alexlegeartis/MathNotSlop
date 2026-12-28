# Overflow exponents under random initial phases of a tandem Jackson network (2004)

**Status.** One original mixed-initial-phase question, independent mathematical, source and scoped-priority review passed. The separate fixed-initial-phase summed-rate question is not counted as new; close later work potentially implies it and its complete text was not accessible.

## Historical source
D. P. Kroese, W. R. W. Scheinhardt and P. G. Taylor, *Spectral properties of the tandem Jackson network, seen as a quasi-birth-and-death process*, Ann. Appl. Probab. 14 (2004), 2057–2089, [DOI](https://doi.org/10.1214/105051604000000477), [arXiv §8 p. 33 / published p. 2088](https://arxiv.org/pdf/math/0503555v1#page=33). A 2003 University of Twente Memorandum 1691 precedes the journal version. The precise source asks about the set of attainable component rates of the row $\mathbf x_1 P_1^K$ for a variable initial phase law at downstream level 1, particularly its stationary law. The fixed-phase Theorem 8.2 and the downstream-killed event in §7 are prior. For stable rates $0<\lambda<\min(\mu_1,\mu_2)$ let $P_k^K(i,j)$ be the probability to first hit downstream level $K$ rather than 0 starting from phase $i$, level $k$ and ending with phase $j$. Write $\rho_\ell=\lambda/\mu_\ell$ and $\eta\in(0,1)$ for the root of $-\lambda-\mu_1-\mu_2(1-z)+2\sqrt{\lambda\mu_1/z}=0$. The source predicts attainable rates in $[\eta,\mu_1/\mu_2)$ if $\mu_1\le\mu_2$ and $[\rho_2,1)$ otherwise. We obtain the entire closed attainable interval, the rate for each geometric law, and exact stationary factorization.

## Main theorem

Put \(C=\lambda+\mu_1+\mu_2\),
\[
 \Phi(u,v)=\lambda u+\mu_1v/u+\mu_2/v-C,
\]
and
\[
 (u_*,v_*)=
 \begin{cases}
 (\sqrt{\mu_1/(\lambda\eta)},1/\eta)&\mu_1\le\mu_2,\\
 (\mu_2/\lambda,\mu_2/\lambda)&\mu_1>\mu_2.
 \end{cases}
\]
For \(1\le u\le u_*\), let \(v(u)\) be the larger positive root of \(\Phi(u,v)=0\), explicitly
\[
 v(u)=\frac{u}{2\mu_1}\left(C-\lambda u+
 \sqrt{(C-\lambda u)^2-4\mu_1\mu_2/u}\right).
\]
Then \(v(u)\ge u\), \(v(1)=\max(1,\mu_2/\mu_1)\), \(v(u_*)=v_*\), and \(v\) is continuous and strictly increasing on \([1,u_*]\).

1. For every fixed \(i,j\ge0,k\ge1\),
\[
 \lim_{K\to\infty}\left(\sum_{\ell\ge0}P_k^K(i,\ell)\right)^{1/K}
 =\lim_{K\to\infty}P_k^K(i,j)^{1/K}=c=1/v_*.
\]
2. For the initial geometric law \(x^{(a)}_i=(1-a)a^i\), \(0<a<1\), put \(b(a)=\min(u_*,1/a)\). Then for each fixed terminal \(j\ge0\),
\[
 \lim_K[({\bf x}^{(a)} P_1^K)_j]^{1/K}
 =\lim_K[{\bf x}^{(a)}P_1^K{\bf 1}]^{1/K}
 =r(a):=1/v(b(a)).
\]
In particular every rate in both source half-open intervals is realized simultaneously for all fixed components and the sum. In fact the **full attainable range of limiting rates** over initial distributions at level \(1\) is the closed interval
\[
 [c,\min(1,\mu_1/\mu_2)].
\]
The right endpoint is attained by a fixed subexponential initial phase law with all polynomial moments. This describes what limits can occur; it does not assert existence of a limit for every arbitrary initial phase law.
3. For the stationary conditional phase distribution \(\pi_i=(1-\rho_1)\rho_1^i\), the stronger exact identity for every \(K\ge2\) holds:
\[
 (\pi P_1^K)_j = \pi_j
 \frac{\mu_2/\lambda-1}{(\mu_2/\lambda)^K-1}.
\]
Thus stationary mixing yields rate \(\rho_2\) in each component and the sum. If the source uses unnormalized stationary row \(\pi_1\), multiply the expression by the stationary probability of level \(1\), a constant independent of \(K\).

## Proof

### 1. The branch and the exponential supermartingale

Uniformize with total potential-event rate \(C\). At \(I,Y>0\) each discrete step is an arrival \(+(1,0)\), a transfer \((-1,1)\), or downstream departure \((0,-1)\), with probabilities \(\lambda/C,\mu_1/C,\mu_2/C\). At \(I=0\) a proposed transfer is replaced by a hold. Stop the process when the level hits \(0\) or \(K\), not at system empty.

In the first bottleneck/equal case \(\mu_1\le\mu_2\), minimize \(\Phi(u,v)\) over positive \(u\); its minimum is
\[
 g(v)=2\sqrt{\lambda\mu_1v}+\mu_2/v-C.
\]
We have \(g(1)=2\sqrt{\lambda\mu_1}-\lambda-\mu_1<0\), and \(g(v)\to+\infty\). Its derivative is \(\sqrt{\lambda\mu_1}/\sqrt v-\mu_2/v^2\), which changes sign from negative to positive at most once. Thus it has a unique root \(v>1\), namely \(v_*=1/\eta\) by the displayed source equation. Direct substitution yields
\[
 g(\mu_2/\lambda)=-(\sqrt{\mu_1}-\sqrt{\mu_2})^2,\quad
 g(\mu_2^2/(\lambda\mu_1))=(\mu_2-\mu_1)(1-\lambda/\mu_2).
\]
Consequently \(\mu_2/\lambda\le v_*\le\mu_2^2/(\lambda\mu_1)\), giving \(1<u_*\le\mu_2/\lambda\) and \(v_*\ge u_*\). At \(u=u_*\), the root \(v_*\) is the larger root since \(\partial_v\Phi(u_*,v_*)=g'(v_*)>0\). In the second bottleneck case \(\mu_1>\mu_2\), direct substitution gives \(\Phi(u_*,v_*)=0\) and \(\partial_v\Phi(u_*,v_*)=\mu_1/u_*-\mu_2/u_*^2>0\), so again this is the larger root.

For \(1\le u\le u_*\), \(\Phi(u,u)=(u-1)(\lambda-\mu_2/u)\le0\). Since \(\Phi(u,v)\to+\infty\) as \(v\downarrow0\) or \(v\uparrow\infty\) for fixed \(u>0\), there are positive roots (possibly equal), and the larger obeys \(v(u)\ge u\). At an interior \(1<u<u_*\) the inequality is strict, so \(v(u)>u\) and \(\partial_v\Phi(u,v(u))>0\). At \(u=1\) the two roots are \(1,\mu_2/\mu_1\), hence the stated endpoint. The quadratic formula shows continuity including its possible coincident endpoint roots. For \(\mu_1\le\mu_2\), the continuous function \(\partial_u\Phi(u,v(u))=\lambda-\mu_1v(u)/u^2\) is negative at \(u=1\). If it vanishes at an interior \(u\), then \(u\) minimizes \(\Phi(\cdot,v(u))\), so \(g(v(u))=0\) and \(v(u)>1\); uniqueness gives \(v(u)=v_*,u=u_*\), contradiction. For \(\mu_1>\mu_2\), \(\lambda u\le\lambda u_*=\mu_2<\mu_1\le\mu_1v(u)/u\), proving the same derivative sign. Implicit differentiation on the interior gives \(v'(u)>0\). Continuity yields strict increase on the closed interval.

For any \(u\in[1,u_*]\), put \(v=v(u)\) and \(F(i,y)=u^iv^y\). On the interior the conditional expected multiplicative increment is
\[
 1+\Phi(u,v)/C=1.
\]
At \(I=0\) the suppressed transfer changes the numerator by \(-\mu_1(v/u-1)\le0\), hence the process \(F\) stopped at the level boundaries is a nonnegative supermartingale. Bounded-time optional sampling and Fatou's lemma (on the event of ever hitting \(K\) before \(0\); no assumption of finite mean hitting time is needed) imply
\[
 \sum_j P_k^K(i,j)\le u^i v^{k-K}, \qquad 1\le k<K. \tag{1}
\]
Here at an upper exit \(F(I,K)\ge v^K\), using \(u\ge1\), and every other term is nonnegative.

For fixed starting \(i,k\), take \(u=u_*\). The limsup over \(K\) of the row-sum root is at most \(c\). The source's exact Theorem 8.2 supplies the reverse bound at level \(1\) for each fixed terminal \(j\). For any fixed \(k>1\), first force \(k-1\) consecutive downstream service steps, leaving the phase unchanged, with probability \((\mu_2/C)^{k-1}>0\), independent of \(K>k\). Then use the level-\(1\) hitting event. Thus each fixed component has liminf root at least \(c\) and lies below the row sum. This proves part 1, including the sum and fixed \(k\) extensions without uniform assumptions on terminal phases. Finite-support initial laws at level \(1\) also have the same limits by finite mixtures.

### 2. Geometric initial distributions: upper bound

Fix \(0<a<1\). For \(1<u<b(a)\), summing (1) with weights \((1-a)a^i\) gives
\[
 {\bf x}^{(a)}P_1^K{\bf1}\le\frac{1-a}{1-au} v(u)^{1-K}.
\]
For fixed \(u\), the \(K\)-root limsup is at most \(1/v(u)\). Let \(u\uparrow b(a)\). Because \(b(a)>1\), the limit exists on this interval of \(u\)'s; continuity gives the desired bound \(r(a)\). If \(a\le1/u_*\), positive mass \(1-a\) at initial phase zero and Theorem 8.2 lower bound for every fixed terminal phase already prove equality. This includes the case \(a=1/u_*\) where summation directly at the endpoint would fail.

### 3. Geometric initial distributions: lower bound when \(a>1/u_*\)

Set \(u=1/a\in(1,u_*)\) and \(v=v(u)\). Define independent tilted increments with probabilities
\[
 p_1=\lambda u/C,\quad p_2=\mu_1v/(u C),\quad p_3=\mu_2/(v C).
\]
They are strictly positive and sum to one by the root equation. Their mean change of the first coordinate equals \(-A\) and second equals \(B\), where
\[
 A=p_2-p_1=-u\partial_u\Phi/C>0,\quad
 B=p_2-p_3=v\partial_v\Phi/C>0.
\]
For each large \(K\), take integer \(m=\lceil K^{2/3}\rceil\), \(n=\lfloor(K-10m)/B\rfloor\), and initial phase \(i_K=\lceil An\rceil+10m\) at level \(1\). For all sufficiently large \(K\), \(n\ge1\) and \(n=O(K)\).

Construct a collection of admissible interior paths under these independent tilted probabilities.
- First force \(m\) transfers. This costs \(p_2^m\) and takes the chain to \((\lceil An\rceil+9m,m+1)\); the whole path stays in \(I>0,0<Y<K\).
- Take \(n\) independent ordinary tilted increments. Require that, in each coordinate, every centered partial sum through \(n\) has absolute value at most \(m/2\). For each coordinate, the increments are independent across time, centered after subtraction of their mean, and bounded; Kolmogorov's maximal inequality and the union bound show this event has probability at least \(1-O(n/m^2)\to1\). No independence between the two coordinates is asserted or needed. For any partial time \(0\le \ell\le n\), the first coordinate is \(\lceil An\rceil+9m-A\ell\) plus the deviation, so it remains at least \(8m\). The second is \(m+1+B\ell\) plus the deviation, and remains at least \(m/2\) and below \(K\). At the final central time the coordinates lie in
\[
 8m\le I\le10m+2,\qquad K-10m\le Y\le K-8m
\]
for all sufficiently large \(K\). Indeed \(K-10m-B<Bn\le K-10m\) and \(0<B\le1\).
- Fix terminal \(j\ge0\) independently of \(K\). For each endpoint of that central event, first force paired transfer followed by downstream service until phase becomes \(j+1\), keeping the level constant at the pair endpoints. The starting phase exceeds \(j+1\) for all large \(K\); all intermediate levels remain below \(K\), and phase is positive. Next force paired upstream arrival followed by transfer until level \(K-1\), keeping phase \(j+1\) at pair endpoints. Finally force one transfer to reach \((j,K)\). These steps number \(O(m)\), uniformly over all endpoints of the central event, and all preterminal states have \(I>0,0<Y<K\). The required completion is a deterministic function of the observed endpoint.

Hence the tilted probability of this entire collection is bounded below by \(p_2^m(1-o(1))p_{\min}^{O(m)}=\exp[-o(K)]\), where \(p_{\min}=\min(p_1,p_2,p_3)>0\); the bound on the number of forced steps can be replaced by one fixed explicit multiple of \(m\) for large \(K\). The independent tilted paths are a convenient probability measure only up to the constructed terminal time, so no change of law at phase zero is used. Because all preterminal states are interior, every original step probability divided by its tilted step probability is the ratio \(F\) before and after the step. The ratio for the complete path is therefore exactly \(u^{i_K-j}v^{1-K}\). This is independent of the particular central path and completion length. Distinct paths terminate only upon their first hit of the upper boundary, so summing their probabilities is legitimate.

We obtain \(P_1^K(i_K,j)\ge e^{-o(K)}u^{i_K-j}v^{1-K}\). Multiplying by the probability of this chosen initial phase, \((1-a)a^{i_K}\), cancels the phase exponential because \(au=1\). Thus
\[
 ({\bf x}^{(a)} P_1^K)_j\ge(1-a)u^{-j}v^{1-K}e^{-o(K)}.
\]
Its limiting lower \(K\)-root is at least \(1/v\). Together with the upper bound for the full sum, this proves all formulas for \(r(a)\). The construction uses only bounded increments, a sublinear margin, and an exact change of measure; it is not an asymptotic assumption about a tilted reflected chain or a simulation.

### 4. All attainable rates, including the right endpoint

Continuous strict increase of \(v\) gives the claimed attainable half-open interval from the geometric laws, because \(r(a)=c\) up to \(a=1/u_*\), then increases continuously to \(1/v(1)=\min(1,\mu_1/\mu_2)\) as \(a\uparrow1\). For an arbitrary fixed distribution on the nonnegative integer initial phase, at least one phase has positive mass. Original Theorem 8.2 gives lower limiting root at least \(c\) in each fixed terminal component, and hence in the sum.

When \(\mu_1<\mu_2\), couple the actual second-queue population with a saturated birth-death queue of arrival rate \(\mu_1\) and service rate \(\mu_2\), both started at level \(1\). Use all potential service-1 points as saturated births and use the same potential downstream-service clock. The actual birth points form a subset (service-1 events with nonzero first queue). Suppressed service at zero preserves order, so the actual second queue cannot exceed the saturated queue before the actual boundary exit. If the actual queue reaches \(K\) first, the saturated queue must already have reached \(K\) before hitting zero: a saturated hit of zero sooner forces actual level zero then or earlier. The gambler's ruin upper bound for any initial phase or mixture is consequently
\[
 {\bf x}P_1^K{\bf1}\le
 \frac{(\mu_2/\mu_1)-1}{(\mu_2/\mu_1)^K-1}.
\]
The rate upper bound is \(\mu_1/\mu_2\); when \(\mu_1\ge\mu_2\) the trivial bound \(1\) suffices. The sum dominates each component.

Let \(q_i=Z^{-1}\exp[-\sqrt{i+1}]\) on \(i\ge0\); \(0<Z<\infty\), and this law has finite moments of all polynomial orders by comparison with the integral of a polynomial times \(\exp(-\sqrt{x})\). For every fixed \(0<a<1\),
\(q_i/[(1-a)a^i]\to\infty\) as \(i\to\infty\), and this ratio has a strictly positive infimum over all \(i\). Hence for some constant \(d_a>0\), the law \(q\) pointwise dominates \(d_ax^{(a)}\). For each fixed \(j\), using the already proved geometric limits, \(\liminf[({\bf q}P_1^K)_j]^{1/K}\ge r(a)\) for every \(a\). Let \(a\uparrow1\). The universal upper bound matches the resulting liminf, proving the upper endpoint attained simultaneously for every fixed \(j\) and the sum. Every possible limit therefore lies in the displayed closed interval and every point is realized. Some arbitrary initial laws could behave irregularly; no universal limit existence is needed or claimed.

### 5. Exact stationary row

Under the conditional stationary initial phase law \(\pi_i=(1-\rho_1)\rho_1^i\), the first queue is a stationary \(M/M/1\) birth-death process independent of the potential downstream-services clock. Its input, service and stationary-phase probabilities are those in Burke's classical setting. Here is the precise stopped-time argument rather than an unjustified application of deterministic-time independence.

Write \(D\) for the actual departure point process from the first queue, on times \([0,\infty)\), and let \(S\) be the independent Poisson downstream-service point process. For each fixed deterministic \(t>0\), stationarity and detailed balance reverse the upstream birth-death path over \([0,t]\) into the same \(M/M/1\) chain. The reversed departures are the reversed chain's arrivals (upward transitions), which can be realized by a rate-\(\lambda\) Poisson process independent of the initial state of the reversed chain, namely \(I(t)\). Consequently \(D|_{[0,t]}\) has the Poisson law and is independent of \(I(t)\); the independent downstream clock can be added to this history without changing independence. Because this holds for every deterministic \(t\), the process \(D\) on \([0,\infty)\) has independent Poisson increments of rate \(\lambda\). This is the time-reversal proof of the relevant Burke property.

Start the second queue at level \(1\). It evolves using precisely \(D\) as arrivals and \(S\) as potential services, suppressing departures at zero. Thus its first boundary time \(\tau=T_{0K}\) is a stopping time relative to the filtration of \((D,S)\), finite almost surely by the usual gambler's ruin chain on the finite interval with strictly positive transition rates, and the event \(E=\{Y(\tau)=K\}\) is known at \(\tau\). Its probability is
\[
 \Pr(E)=\frac{(\mu_2/\lambda)-1}{(\mu_2/\lambda)^K-1}.
\]
For mesh \(h>0\), let \(\tau_h=h\lceil\tau/h\rceil\). For each integer \(\ell\ge0\), the event \(\{\tau_h=\ell h\}\cap E\) is determined by the two clock histories up to \(\ell h\) (the null case \(\tau=0\) is irrelevant since \(K\ge2\)). Deterministic-time independence proves
\[
 \Pr(I(\tau_h)=j,E)
 =\sum_{\ell\ge0}\pi_j\Pr(\tau_h=\ell h,E)=\pi_j\Pr(E).
\]
As \(h\downarrow0\), \(\tau_h\ge\tau,\ \tau_h-\tau<h\); right continuity of the nonexplosive integer-valued queue path gives \(I(\tau_h)\to I(\tau)\), eventually equal. Dominated convergence now proves the exact stopped-time factorization. This argument specifically uses the upstream process's stationarity and independence of the second service clock; it does not claim independent phase at arbitrary stopping times involving the upstream state.

This proves the original mixed-phase attainable-rate question and the stronger optimal range. The fixed-initial-phase row-sum statement used as a supporting lemma is also proved mathematically but is not counted as a new solution because of the close inaccessible priority literature. All claims concern the literal infinite-buffer and stable-rate scope.


## Related work and scope
Kroese and Nicola (1999, 2002) used exponential change-of-measure methods for tandem overflow and established the second-bottleneck case. Khanchi (2011) studies conditional phases at high-level hits before return to a starting level or state; its full text was inaccessible, and we do not claim new resolution of the fixed-initial summed-phase question. Burke's output theorem and reversible M/M/1 time reversal are classical. The stationary formula is an explicit application of that prior. No universal existence of limiting rates over all initial distributions, and no absolute historical priority, is asserted. The result is about downstream-buffer empty boundaries, not whole-system empty.

Research led by OpenAI Dot. Independent mathematical, source and scoped-priority review by OpenAI Dot; no human or proof-assistant verification claimed.
