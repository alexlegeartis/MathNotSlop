# No Nondegenerate Quenched Limit for Mean-Zero IID Cookie Walks on the Line (2012)

Written by Alexey Kravatskiy.  
Research led by OpenAI Dot.

## Original question

On its \(k\)-th departure from \(x\), a cookie walk uses a transition probability vector \(\omega(x,\cdot,k)\). Kosygina and Zerner consider vectors that are independent and identically distributed over sites and visit numbers. Averaging over the environment gives an ordinary random walk. They raise the question of whether the central limit behavior also holds in a fixed environment:

> Nevertheless it is not obvious that the distribution of \(X\) under \(P_{x,\omega}\) satisfies for \(\mathbb P\)-almost all \(\omega\) a central limit theorem as well.
>
> [Kosygina and Zerner, Problem and Example 6.17(b), 2012](https://arxiv.org/pdf/1204.1895v1#page=33); published 2013, p. 152.

## Theorem

Let \(p_{x,k}\in[0,1]\) be the probability to jump right from \(x\) on the \(k\)-th departure. Suppose these variables are iid, nonconstant and of mean \(1/2\). For any deterministic positive scales \(b_n\), any measurable environment-dependent centers \(a_n(\omega)\), and any deterministic subsequence, the laws
\[
 P_\omega\big((X_n-a_n(\omega))/b_n\in\cdot\big)
\]
cannot converge weakly in environment probability to a random law that is nondegenerate with positive probability. In particular, iid \(p_{x,k}\) taking values \(1/4\) and \(3/4\) with equal probabilities yield a simple symmetric walk under averaging, but no nondegenerate quenched limit. By contrast, when \(p_{x,k}=1/2\) identically both laws are simple symmetric walk.

Here \(\mathbb P\) denotes the environment law and \(P_0\) the averaged path law from \(0\). At each step the queried cookie has never been used: reveal its variable and a fresh jump coin. This shows more generally that for product laws on cookies, possibly with different coordinate marginals, the averaged step conditional on the path is given by the mean of the next unused cookie. In the unmodified model that mean is \(1/2\).

## Diffusive separation of two replicas

Write \(\beta_i=2p_i-1\) for the cookie at \(i=(x,k)\), and \(m=\mathbb E\beta_i^2\). We have \(m>0\). If \(m=1\), every quenched path is deterministic and any weak limit of point masses is a point mass. For \(m<1\), generate independent signs \(A_i\) conditional on the environment, with \(\mathbb E[A_i\mid\omega]=\beta_i\). The walk obtained by following the arrows has law \(P_\omega\). Its endpoint \(X_n=F(A)\) depends on finitely many arrows, and under averaging those arrows are independent fair signs. Write the mean-zero Walsh expansion \(F(A)=\sum_{S\ne\varnothing}c_S\prod_{i\in S}A_i\). Products of the \(\beta_i\)'s over distinct \(S\) are orthogonal with squared norms \(m^{|S|}\). Consequently
\[
 \mathbb E[(E_\omega X_n)^2]
 =\sum_{S\ne\varnothing}c_S^2 m^{|S|}
 \le m\sum_{S\ne\varnothing}c_S^2 =mn .
\]
For \(X_n'\) an independent copy conditional on \(\omega\), the averaged second moment of \(X_n-X_n'\) is at least \(2(1-m)n\); its fourth moment is at most \(48n^2\), by the symmetric-walk fourth moment and \((a-b)^4\le8(a^4+b^4)\). Paley–Zygmund gives
\[
 \Pr\bigl(|X_n-X'_n|\ge\sqrt{(1-m)n}\bigr)\ge (1-m)^2/48. \tag{1}
\]

## A finite change of measure that confines the endpoint

For each \(\varepsilon,\delta>0\), construct environment densities \(D_n\) with
\[
 \mathbb E D_n=1,\quad \sup_n\mathbb E D_n^2<\infty,\quad
 \mathbb E[D_nZ]\longrightarrow\mathbb E Z
 \quad\text{for each bounded environment observable }Z, \tag{2}
\]
and
\[
 \limsup_n \mathbb E[D_nP_\omega(|X_n|>\varepsilon\sqrt n)]\le\delta. \tag{3}
\]
Choose constants \(c,R,H>0\), fixing \(c\) first. Put \(u=c/\sqrt n\). In the rectangle \(|x|\le R\sqrt n,\ 1\le k\le H\sqrt n\), multiply the cookie density at \((x,k)\) by \(1-u\,\operatorname{sgn}(x)\beta_{x,k}/m\), and leave the other cookies unchanged. These factors are positive and mean one for large \(n\); for the finitely many other \(n\) take \(D_n=1\). Each factor has second moment at most \(1+u^2/m\), and there are \(O(RHn)\) factors. For a fixed finite set of cookies the conditional mean of \(D_n\) is a product of finitely many factors tending uniformly to \(1\). Approximating a bounded observable by its finite-coordinate conditional expectations in \(L^2\) proves (2).

The tilted averaged path law \(\overline Q_n\) has mean increment \(-u\operatorname{sgn}(x)\) inside the rectangle and zero outside. First compare to the untruncated restoring Markov walk with this restoring mean at every visit, of path law \(Q_n\). Its absolute-value chain makes the move \(0\to1\), and at positive sites jumps left with probability \(p_*=(1+u)/2\) and right with \(q_*=(1-u)/2\). The stationary law is \(\pi(0)=u/(1+u)\), \(\pi(r)=\pi(0)p_*^{-1}(q_*/p_*)^{r-1}\) for \(r\ge1\), by detailed balance. Both parities have mass \(1/2\). A chain started at \(0\) can be coupled below one started under \(\pi\) conditioned to be even: their parities agree, unequal states differ by at least two, and equal states can use the same move. Thus \(Q_n(|X_n|\ge r)\le2(q_*/p_*)^{r-1}\). At \(r=\lfloor\varepsilon\sqrt n\rfloor+1\) the upper limit is at most \(2e^{-2c\varepsilon}\). Choose \(c\) so this is below \(\delta/2\).

For the cutoff, let \(K\) be the number of steps before time \(n\) whose departure coordinate lies outside the rectangle. Under \(P_0\) the position contribution to \(E_0(K/n)\) is \(O(R^{-2})\) by the maximal inequality. For the visit-index contribution, the number of such departures is bounded by \((H\sqrt n)^{-1}\sum_x L_n(x)^2\), with \(L_n(x)\) the number of departures from \(x\) in the first \(n\) steps. The elementary return bound gives
\[
 E_0 \sum_x L_n(x)^2
 =n+2\sum_{s=1}^{n-1}(n-s)P_0(X_s=0)\le C n^{3/2}.
\]
It follows that \(E_0(K/n)\le C'(R^{-2}+H^{-1})\). The path likelihood of \(Q_n\) relative to \(P_0\) is a product of factors \(1-u\operatorname{sgn}(X_t)(X_{t+1}-X_t)\). Its second moment is at most \((1+u^2)^n\le e^{c^2}\), by stepwise conditioning. Cauchy–Schwarz and \(0\le K/n\le1\) imply
\[
 E_{Q_n}(K/n)\le e^{c^2/2}\big[C'(R^{-2}+H^{-1})\big]^{1/2}.
\]
The conditional \(Q_n\) and \(\overline Q_n\) step laws coincide inside the rectangle; outside it their relative entropy is at most \(u^2\) by the chi-squared bound against a fair sign. The entropy chain rule yields \(D_{\mathrm{KL}}(Q_n\|\overline Q_n)\le u^2 E_{Q_n}K\). At fixed \(c\), take \(R,H\) large so total variation is at most \(\delta/2\), by Pinsker. This proves (3).

## Exclusion of any nondegenerate weak limit

Assume the conditional law of \((X_n-a_n(\omega))/b_n\) converges weakly in probability to a possibly random \(\nu_\omega\). Continuity of product and subtraction implies convergence in probability of the conditional pair-difference laws and thus tightness after averaging. Equation (1) excludes a subsequence with \(b_n/\sqrt n\to0\). If \(b_n/\sqrt n\to\infty\), the pair difference divided by \(b_n\) tends to zero by the marginal second moments, so \(\nu_\omega\) is a point mass almost surely. Any remaining case has a subsequence \(b_n/\sqrt n\to b\in(0,\infty)\).

Let \(G_n(\omega)=E_\omega^{\otimes2}[1\wedge|X_n-X_n'|/b_n]\) and \(G(\omega)=\iint(1\wedge|s-t|)\nu_\omega(ds)\nu_\omega(dt)\). Then \(G_n\to G\) in \(L^2\) by boundedness and convergence in probability. For each fixed \(\varepsilon,\delta\), (2) and Cauchy–Schwarz give \(\mathbb E[D_nG_n]\to\mathbb E G\). The union bound and (3) give \(\mathbb E G\le2\varepsilon/b+2\delta\). Letting both tend to zero gives \(G=0\) almost surely. This contradicts the positive lower bound on \(\liminf_n\mathbb E G_n\) from (1). The argument is unaffected by any choice of center because the two independent replicas use the same center.

## Related Work

The conclusion addresses part (b), not the separate existence request or the random-centering example in part (a). The proof uses the usual arrow representation, but the environment tilt controls the difference of two replicas rather than only the quenched mean. [Rassoul-Agha and Seppäläinen (2005)](https://doi.org/10.1007/s00440-004-0424-1) study environments indexed by absolute time, not visit number. [Kosygina and Peterson (2017)](https://arxiv.org/abs/1504.06280) provide averaged limit theorems for Markovian cookie stacks, a setting that includes independent cookies.

For a positive fully iid example, in \(d\ge2\) choose two different uniformly elliptic cookie probability vectors, both assigning equal probabilities to opposite directions, and draw independently at each visit index and site. For each fixed environment this is a bounded-increment martingale. The consumed cookies are iid under the joint law; the strong law and Fubini give predictable bracket convergence in almost every environment. The standard [multidimensional martingale FCLT](https://doi.org/10.1214/07-PS122), Theorem 2.1(ii), gives a quenched Brownian limit with positive definite covariance. No general classification is asserted for higher dimensions or for nonzero drift in dimension one.

## AI Usage

OpenAI Dot developed the replica separation via the arrow Walsh expansion and the localized restoring tilt, and assembled the proof.

## AI Reviewers

A separate OpenAI research agent checked the replica moments, the tilted environment and finite-box entropy bounds, and the non-convergence argument and source scope.

