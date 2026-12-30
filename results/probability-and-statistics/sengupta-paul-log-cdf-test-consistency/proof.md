# Consistency of the Log-CDF Concavity Test and the Role of Tail Weights (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

The least-concave-majorant test of Sengupta and Paul for log-concavity of a distribution function is not consistent with its unweighted statistic, even against absolutely continuous alternatives of bounded support. More generally, inconsistency holds for uniformly bounded weights bounded away from zero. For weights of the form $w(j/n)$, with $w$ continuous and positive on $(0,1]$, consistency against every continuous alternative holds exactly when $w(0)=0$. The distinction follows from the limiting null represented on a common sequence of exponential arrival times.



## Original question
Sengupta and Paul [Sengupta and Paul (2005)](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf) propose a statistic measuring the discrepancy between the logarithm of the empirical distribution function and its least concave majorant (LCM). They establish consistency under a restriction that supplies a positive mass at zero, and remove that restriction in Section 4. In the circulated preprint, cited as 2005 in the later literature and referring to an earlier 2004 technical report, they ask on [p. 9](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf#page=9):
> consistency of the test for general $F$ remains an open question.
The exact earlier technical report, ASD/2004/7, is not available here. We address the test in the accessible preprint, in particular both deterministic weighting schemes investigated in its Tables 1–3.

Let $F$ be a distribution function on $[0,\infty)$ and $F_n$ its empirical distribution function. For order statistics $X_{1:n}\leq\cdots\leq X_{n:n}$ put
$$
v_j=\log F_n(X_{j:n}),\qquad
g_j=C_{\log F_n}(X_{j:n}),\qquad
d_n=\max_{1<j<n}w_{j,n}(g_j-v_j),
$$
where $C$ denotes the LCM and the weights are nonnegative. For distinct observations $v_j=\log(j/n)$. If observations are tied, use the common ordinate at the last rank of each tie, as specified in Remark 3.1 of [Sengupta and Paul (2005)](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf). Lemma 2.1 of that paper identifies the LCM values at these nodes with the finite upper concave envelope. Its values are the maxima of interpolating chords through two nodes on either side of the given node, with the point itself also allowed. This follows by maximizing a linear combination of ordinates with weights having the prescribed barycentre; an extreme point of this simplex slice uses at most two nodes.

For $0<p<1$, the worst-case null distribution has distribution function $F_p^*(x)=p^{1-x}$ on $[0,1)$, with zero to the left and one from $1$ onwards. Write $c_{\alpha,n}(p)$ for the $(1-\alpha)$ quantile of $d_n$ under $F_p^*$, and
$$
c_{\alpha,n}=\lim_{p\downarrow0}c_{\alpha,n}(p).
$$
The limit is finite by Theorem 4.1 of [Sengupta and Paul (2005)](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf). The rejection region in question is $d_n>c_{\alpha,n}$.

**Theorem.**
Fix $0<\alpha<1$.

- If $0<m\leq w_{j,n}\leq M<\infty$ uniformly, then there exists an absolutely continuous, compactly supported, non-log-concave distribution $F$ such that $\limsup_{n\to\infty}\mathbb P_F(d_n>c_{\alpha,n})<1$.
- Suppose $w_{j,n}=w(j/n)$, where $w:[0,1]\to[0,\infty)$ is continuous and positive on $(0,1]$. The test is consistent against every continuous non-log-concave distribution if and only if $w(0)=0$.



## The common null representation

Use uniform order statistics $U_{1:n}<\cdots<U_{n:n}$. The inverse-distribution formula already appears in the proof of Theorem 4.1 of [Sengupta and Paul (2005), p. 29](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf): on $p<U_{1:n}$ the null order statistics are $1-\log U_{j:n}/\log p$. The probability of this event tends to one as $p\downarrow0$ for fixed $n$. An increasing affine change of abscissa and an additive change of all ordinates preserve the LCM gaps. Thus the null statistic agrees on that event with $B_n$, the weighted upper-hull gap of the points $(\log U_{j:n},\log j)$. In particular, without any continuity assumption on quantiles,
$$
\begin{aligned}
\mathbb P(B_n>a)>\alpha&\ \Longrightarrow\ c_{\alpha,n}\geq a,\\
\mathbb P(B_n>a)<\alpha&\ \Longrightarrow\ c_{\alpha,n}\leq a.
\end{aligned}
$$
Indeed the probabilities under the fixed-$p$ null differ by at most $1-(1-p)^n$, and a strict inequality persists for small enough $p$.

Let $E_i$ be independent mean-one exponential variables and $\Gamma_j=\sum_{i=1}^j E_i$. The vector $(\Gamma_j/\Gamma_{n+1})_{j=1}^n$ has the law of the uniform order statistics. Changing variables from $n+1$ exponentials to their sum and normalized spacings gives a density constant on the simplex of spacings; cumulative sums of these spacings are the order statistics. The common translation by $-\log\Gamma_{n+1}$ in the abscissae does not affect the hull gaps. We may therefore realize $B_n$ simultaneously for all $n$ on the first $n$ points
$$
(x_j,y_j)=(\log\Gamma_j,\log j),\qquad
e_j=y_j-x_j,\qquad K=\sup_{j\geq1}|e_j|.
$$
By the strong law, $e_j\to0$ and $K<\infty$ almost surely. The unweighted gap at a node is the maximum over chords spanning it of
$$
(1-t)e_i+te_k-e_j,\qquad t=\frac{x_j-x_i}{x_k-x_i}.
$$
Thus every gap lies in $[0,2K]$.

## Weights bounded away from zero

The maximum unweighted gap $G_n$ on the first $n$ nodes is nondecreasing. Almost surely some finite triple has strictly positive gap. To see this, successive slopes are
$$
s_j=\frac{\log(1+1/j)}{\log(1+E_{j+1}/\Gamma_j)}.
$$
Along any subsequence on which $E_{j+1}$ stays bounded above and away from zero, the strong law and $\log(1+z)\sim z$ give $s_jE_{j+1}\to1$. Infinitely many disjoint pairs $(E_{2k+1},E_{2k+2})$ fall in $[2,3]\times[1/10,1/5]$, by independence and Borel–Cantelli. For large such $k$, $s_{2k}<s_{2k+1}$, so the intermediate point lies strictly below the chord through its neighbours. Hence $G_\infty=\lim G_n>0$ almost surely.

For weights bounded below by $m>0$, $B_n\geq mG_n$. Choose $a>0$ and then $n_0$ so that $\mathbb P(mG_{n_0}>a)>\alpha$. This is possible since $G_\infty>0$ almost surely. The first cutoff inequality above gives $c_{\alpha,n}\geq a$ for all $n\geq n_0$.

**Lemma.**
For every $\eta>0$, $\mathbb P(K<\eta)>0$.

*Proof.*
Choose $0<\delta<1/2$ such that $|r-1|<\delta$ implies $|\log r|<\eta$. Take $N$ large and require the first $N$ exponentials to lie in $(1-\delta/4,1+\delta/4)$, an event of positive probability. Independently define $Z_k=\sum_{i=N+1}^{N+k}(E_i-1)$. By Kolmogorov's maximal inequality, the probability of some $k\leq2^{r+1}N$ with $|Z_k|\geq(\delta/2)2^rN$ is at most $8/(\delta^2 2^rN)$, for each $r\geq0$. The sum of these bounds is $16/(\delta^2N)<1/2$ for large $N$. On the complementary event, $|Z_k|<(\delta/2)(N+k)$ for every $k\geq1$. Together with the restriction on the first $N$ increments this gives $|\Gamma_j/j-1|<\delta$ for every $j$, hence $K<\eta$. The two events are independent, with positive probabilities.


Define a log-concave reference distribution $G$ by $G(x)=0$ for $x\leq0$ and
$$
\log G(x)=
\begin{cases}
\log x-2,&0<x\leq1,\\
x-3,&1\leq x\leq3,\\
0,&x\geq3.
\end{cases}
$$
Let $\phi$ be a nonzero smooth function supported in $(1,3)$, with $\|\phi\|_\infty\leq1$, and put $F(x)=G(x)e^{\varepsilon\phi(x)}$. For sufficiently small $\varepsilon>0$, $\varepsilon\|\phi'\|_\infty<1$, so $F$ is an absolutely continuous distribution function with positive density in $(0,3)$, and $\sup_{x>0}|\log F(x)-\log G(x)|\leq\varepsilon$. It is not log-concave: $\phi''>0$ somewhere, whereas $\log G$ is affine on $(1,3)$.

Couple the order statistics from $F$ by $X_{j:n}=F^{-1}(\Gamma_j/\Gamma_{n+1})$. This has the correct sample law for each $n$. Since $F$ is continuous and strictly increasing on its support, $\log F(X_{j:n})=\log\Gamma_j-\log\Gamma_{n+1}$. Therefore the absolute discrepancy of all sample ordinates from $\log G$ is bounded by
$$
R_n=\varepsilon+K+|\log(\Gamma_{n+1}/n)|.
$$
The concave function $\log G+R_n$ majorizes the sample nodes, so all their hull gaps are bounded by $2R_n$. Consequently $d_n\leq2M R_n$. Choose both $\varepsilon$ and $\eta$ less than $a/(16M)$. On the positive-probability event $K<\eta$, the strong law gives eventually $|\log(\Gamma_{n+1}/n)|<a/(16M)$, and then $d_n<a\leq c_{\alpha,n}$. Fatou's lemma for the acceptance indicators in this coupling shows
$$
\liminf_{n\to\infty}\mathbb P_F(d_n\leq c_{\alpha,n})\geq\mathbb P(K<\eta)>0.
$$
Only the marginal sample law at each $n$ is used in this argument; a nested sample coupling is unnecessary. Part 1 follows.

## Vanishing weights and continuous alternatives

Now suppose $w(0)=0$. We prove $B_n\to0$ almost surely in the common null representation. Fix a realization with $K<\infty$ and $e_i\to0$. For $j\leq\delta n$ the weighted gaps are bounded by $2K\sup_{u\leq\delta}w(u)$. For $j\geq\delta n$, consider any chord $i\leq j\leq k\leq n$. If $i\geq N$, all three errors are bounded by $\sup_{\ell\geq N}|e_\ell|$. If $i<N$, the coefficient of $e_i$ in the chord is
$$
\frac{x_k-x_j}{x_k-x_i}\leq
\frac{\log(1/\delta)+o(1)}
{\log(\delta n)-\max_{\ell<N}x_\ell+o(1)}
\longrightarrow0
$$
uniformly over such chords, because $x_\ell=\log\ell+o(1)$. The other two errors tend uniformly to zero. First making $N$ large, then letting $\delta\downarrow0$, proves $B_n\to0$, since $w$ is bounded and vanishes at zero. The second cutoff inequality gives $c_{\alpha,n}\to0$.

Let $F$ be any continuous non-log-concave distribution. There are finite $z_1<z_2<z_3$ at which $\log F$ violates the chord inequality strictly, with $F(z_1)>0$ and $F(z_3)>F(z_2)$. In particular $0<F(z_2)<1$. These points may be moved into the closed support without destroying the strict gap. Replace $z_1,z_3$ by the left endpoints of their $F$-level sets and $z_2$ by the right endpoint of its level set. The endpoints are finite, belong to the support, and remain strictly ordered: the upper level is larger than the middle one; when the lower and middle levels coincide the two distinct endpoints of the nontrivial plateau remain distinct. Moving these outer points left and the middle point right can only increase the interpolation coefficient of the greater ordinate, while all three ordinates are unchanged. The violation persists.

For nested iid samples from $F$, every neighbourhood of each support point has positive probability; hence sample nodes approach the three points almost surely. By the Glivenko–Cantelli theorem, continuity of $F$, and positivity of the three levels, their sample log-ordinates converge to the corresponding population ordinates. There are almost surely no ties, so the middle node rank divided by $n$ converges to $F(z_2)>0$. The strict sample chord gap is eventually bounded below by a positive constant, as is its weight $w(j/n)$. As $c_{\alpha,n}\to0$, the test rejects eventually almost surely. No boundedness of the support or continuity of the quantile function is needed.

If $w(0)>0$, continuity and positivity on the compact interval imply $0<m\leq w\leq M$, so Part 1 applies. This proves the claimed equivalence. In particular the unweighted statistic is inconsistent, while the other weighting scheme in Table 2 of [Sengupta and Paul (2005)](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf), $w(u)=\min(1,-1/\log u)$ with its continuous endpoint values, is consistent on the atomless class.

## Atoms and related work
The unrestricted class in the original hypothesis also permits distributions with atoms. For a law placing mass $1/2$ each at 1 and 2, the log-CDF has a strict chord violation, but the sample has at most two distinct nodes. The LCM agrees at both nodes, and $d_n=0$ regardless of its weights. Thus no choice of these node weights can yield consistency over the full unrestricted class. This elementary observation is separate from the continuous obstruction established above.

The source's fixed-$p$ consistency theorem (Theorem 3.5 and its proof, pp. 26–27) already uses a strict population chord and empirical convergence. Its Theorem 4.1 proof gives the fixed-$n$ inverse transform used here. Moreover, Table 5 (p. 17) reports low and sometimes decreasing finite-sample power for the unweighted statistic, while Tables 1–3 show different cutoff trends under the two weighting choices. These observations did not settle the asymptotic question. The shared arrival-time representation, the positive-probability bound for the uniform log-error, and the vanishing-weight cutoff argument give the required asymptotic distinction.

Lando, Arab and Oliveira [Lando, Arab and Oliveira (2022)](https://doi.org/10.1016/j.jspi.2022.05.004) analyze a different convex-minorant statistic for increasing odds rate distributions, trimming its upper quantiles; their Section 4 and Theorem 18 discuss an analogous cutoff issue and take the trimming parameter to zero after the sample-size limit. That procedure does not answer the exact untrimmed log-CDF test considered here. Dümbgen and Rufibach [Dümbgen and Rufibach (2009)](https://doi.org/10.3150/08-BEJ141) study log-concave density estimation; Arab, Lando and Oliveira [Arab, Lando and Oliveira (2025)](https://doi.org/10.1017/jpr.2024.121) study expected order statistics and cite the log-CDF estimator. Levi, Perakis and Uichanco [Levi, Perakis and Uichanco (2015)](https://doi.org/10.1287/opre.2015.1422) cite the source in a newsvendor application. Sengupta's encyclopedia article [Sengupta (2006)](https://doi.org/10.1002/0471667196.ess3130) reviews log-concavity; its full text was not available, and its displayed references do not include the 2005 test. No result is claimed here for the different total-time-since-failure test of the original paper.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers
Two independent OpenAI Dot researchers, the second reviewing without access to the first verdict, checked the mathematical argument, original question and related literature within the stated scope.

## References

- [Sengupta and Paul (2005)](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf)
- [Lando, Arab and Oliveira (2022)](https://doi.org/10.1016/j.jspi.2022.05.004)
- [Dümbgen and Rufibach (2009)](https://doi.org/10.3150/08-BEJ141)
- [Arab, Lando and Oliveira (2025)](https://doi.org/10.1017/jpr.2024.121)
- [Levi, Perakis and Uichanco (2015)](https://doi.org/10.1287/opre.2015.1422)
- [Sengupta (2006)](https://doi.org/10.1002/0471667196.ess3130)
