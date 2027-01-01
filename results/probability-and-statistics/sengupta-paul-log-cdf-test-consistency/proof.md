# Consistency of the log-CDF concavity test (2005)

Note 2457. First published 30 December 2026; revised 1 January 2027.

Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that Sengupta and Paul's log-CDF concavity test (2005), at every fixed level $0<\alpha<1$, is inconsistent against some absolutely continuous distributions of compact support on $[0,\infty)$ when its rank weights are bounded above and away from zero. For continuous rank weights $w(j/n)$ positive on $(0,1]$, it is consistent against every continuous non-log-concave life distribution precisely when $w(0)=0$. This distinguishes the two weighting schemes in the original paper. If atoms are allowed, no admissible rank weights give universal consistency with the same cutoff rule.

Debasis Sengupta and Debashis Paul [7, Theorem 3.5, p. 8] establish consistency of their least-concave-majorant (LCM) test when a positive lower bound on the mass at zero is known. After removing this restriction in Section 4, they ask on p. 9 whether consistency holds for general $F$. We address this log-CDF test, not the separate total-time-since-failure test. The accessible circulated preprint is cited as 2005 by Dümbgen and Rufibach [3, p. 68]; the earlier technical report ASD/2004/7 is not available here.

Throughout, fix $0<\alpha<1$ and a life distribution $F$, supported on $[0,\infty)$. Its CDF is log-concave if
$$
 F((1-t)a+tb)\ge F(a)^{1-t}F(b)^t
 \qquad (a<b,\ 0<t<1),
$$
with a zero right-hand side if either endpoint has value zero. We call weights admissible if all interior rank weights $w_{j,n}$, $1<j<n$, are finite and nonnegative; the endpoint weights are immaterial.

Write $X_{1:n}\le\cdots\le X_{n:n}$ for the iid sample in increasing order and $y_j=\log F_n(X_{j:n})$, where $F_n$ is the empirical CDF. Thus $y_j=\log(j/n)$ when there are no ties; in a tie all ordinates are the log of the last rank divided by $n$, as specified in [7, Remark 3.1, p. 6]. Writing $C_{\log F_n}$ for the least concave majorant, their statistic is
$$
 d_n=\max_{1<j<n}w_{j,n}(C_{\log F_n}(X_{j:n})-y_j).
$$
By [7, Lemma 2.1, Eq. (4), p. 4], it is the maximum of zero and the weighted gaps
$$
 w_{j,n}\bigl((1-t)y_i+t y_k-y_j\bigr),
 \qquad t=\frac{X_{j:n}-X_{i:n}}{X_{k:n}-X_{i:n}},
$$
over $1\le i<j<k\le n$ with strictly ordered abscissae. At a distinct node the LCM value is the maximum of its ordinate and chords through nodes on either side. A tied node can use any intermediate rank having its common ordinate and abscissa. Endpoints of the distinct nodes have zero gap. Increasing affine changes of abscissae and additive changes of ordinates preserve the gaps.

For $0<p<1$, the reference null has distribution function $F_p^*(x)=0$ for $x<0$, $p^{1-x}$ for $0\le x<1$, and $1$ for $x\ge1$. Let $c_{\alpha,n}(p)$ be the lower $1-\alpha$ quantile of $d_n$ under $F_p^*$, the infimum of thresholds whose strict upper-tail probability is at most $\alpha$. Sengupta and Paul [7, Theorem 4.1, pp. 8, 29–31] prove that $c_{\alpha,n}(p)$ increases to a finite $c_{\alpha,n}$ as $p\downarrow0$, for each fixed $n$. Its proposed rejection region is $d_n>c_{\alpha,n}$ [7, Eqs. (11)–(12)]. We may restrict to $n\ge3$, since smaller samples have no interior three-point discrepancy.

**Theorem 1.** For the test defined above and every fixed $0<\alpha<1$:

1. If $0<m\le w_{j,n}\le M<\infty$ uniformly over all interior ranks and sample sizes $n\ge3$, there exists an absolutely continuous non-log-concave distribution $F$ supported on $[0,1]$ with $\limsup_{n\to\infty}\mathbb P_F(d_n>c_{\alpha,n})<1$.
2. If $w_{j,n}=w(j/n)$, where $w:[0,1]\to[0,\infty)$ is continuous and positive on $(0,1]$, the test is consistent against every continuous non-log-concave life distribution if and only if $w(0)=0$. In particular, Table 1's constant weights are inconsistent and Table 2's logarithmic weights are consistent on continuous distributions.
3. No admissible rank weights with this cutoff rule yield consistency against all non-log-concave life distributions when atoms are allowed.

**Proof.** The main distinction is whether the extreme early ranks retain appreciable weight as the sample size grows. A common arrival process makes their contribution to the null cutoff explicit.

## A common null law

Let $E_0,E_1,\ldots$ be independent mean-one exponential variables and $\Gamma_j=\sum_{i=0}^{j-1} E_i$. For each $n$ the vector $U_{j,n}=\Gamma_j/\Gamma_{n+1}$, $1\le j\le n$, has the uniform order-statistic law. This classical normalized-exponential representation is [2, Theorem 6.6(d), §6.4.2], p. 201 of the [author-hosted chapter](https://www.stat.purdue.edu/~dasgupta/orderstats.pdf); it also follows by changing the independent exponential densities to their sum and normalized spacings, whose joint density is constant on the simplex. We use these vectors simultaneously on a single probability space, but they need not be nested samples.

The null quantile transformation is
$$
 Q_p(u)=\max(0,1-\log u/\log p),\qquad 0<u<1.
$$
It is nondecreasing; its uniform pushforward has the CDF $F_p^*$ (the atom of mass $p$ corresponds to $u\le p$). This is the inverse used in [7, proof of Theorem 4.1, p. 29]. We explain why the finite cutoff theorem applies with our quantile convention and all admissible weights. Since gaps are affine invariant, compare the logarithmic abscissae $\max(\log p,\log U_{j,n})$ directly. When $p$ decreases, an old strictly ordered triple with all three nodes above the clipped block is unchanged. If its left endpoint lies in that block (even a singleton), represent it by the last rank of that block. As $p$ decreases, this endpoint moves weakly left in the logarithmic coordinates and keeps its last-rank ordinate (if the block shrinks it becomes a distinct node); the other two nodes and their ordinates are unchanged. The coefficient of the greater ordinate increases, so no old weighted gap decreases. Hence the lower quantile is nondecreasing as $p\downarrow0$. It is bounded by $M_n\log n$, where $M_n=\max_{1<j<n}w_{j,n}$; each log-ordinate is in $[-\log n,0]$. This proves the finite right limit for the lower quantile, including weights larger than one.

For fixed $n$, on almost every arrival path all $U_{j,n}>p$ when $p>0$ is sufficiently small. The nodes $Q_p(U_{j,n})$ are then an increasing affine transform of $x_j=\log\Gamma_j$; their log ranks differ from $y_j=\log j$ by a constant. Hence the null statistic eventually equals the weighted chord maximum $B_n$ on the first $n$ points $(x_j,y_j)$, as $p\downarrow0$ on each such path. Dominated convergence gives convergence of the upper-tail probabilities at every fixed threshold to those of $B_n$.

Consequently, without continuity assumptions on quantiles,
$$
 \mathbb P(B_n>a)>\alpha\Longrightarrow c_{\alpha,n}\ge a,
 \qquad
 \mathbb P(B_n>a)<\alpha\Longrightarrow c_{\alpha,n}\le a. \tag{1}
$$
Indeed each strict comparison persists for sufficiently small $p$, so the lower-quantile inequality is preserved in the source's fixed-$n$ limit. All cutoffs are nonnegative.

Put $e_j=y_j-x_j$. The strong law gives $\Gamma_j/j\to1$, hence $e_j\to0$ and $K=\sup_{j\ge1}|e_j|<\infty$ almost surely. By the affine interpolation identity, a chord discrepancy is $(1-t)e_i+te_k-e_j$, which is at most $2K$.

## A positive lower bound for nonvanishing weights

Let $G_n$ be the unweighted chord maximum on the first $n$ points. It is nondecreasing. Almost surely there exists $j\ge1$ with $E_j\ge2$ and $0<E_{j+1}\le1/5$. To see this without an additional limit theorem, let $A$ be the event of no such pair and $A'$ the same event on the arrival sequence shifted by three. Then $A\subset A'$ and they have equal probabilities. The event $P$ that the first three increments belong respectively to $(1/10,1/5],(2,3],(1/10,1/5]$ has positive probability and is independent of $A'$. It excludes $A$, so $P\cap A'\subset A'\setminus A$, a null event. Thus $\mathbb P(A)=0$.

For such a pair set $g=\Gamma_j>0,c=E_j,d=E_{j+1}$. The successive slopes at ranks $j,j+1,j+2$ are
$$
 \frac{\log(j+1)-\log j}{\log(g+c)-\log g},
 \qquad
 \frac{\log(j+2)-\log(j+1)}{\log(g+c+d)-\log(g+c)}.
$$
For $a,b>0$, $b/(a+b)\le\log(a+b)-\log a\le b/a$, by the tangent bound $\log u\le u-1$. Thus the first numerator times the second denominator is at most $d/[j(g+c)]$, while the second numerator times the first denominator is at least $c/[(j+2)(g+c)]$. The former is strictly smaller, since $d\le1/5$, $c\ge2$, and $j+2\le3j$. The middle point lies strictly below the chord. In particular $G_n>0$ eventually on almost every path.

If the interior weights satisfy $m\le w_{j,n}\le M$ with $m>0$, then $B_n\ge mG_N$ for every $n\ge N$. The increasing events $\{mG_N>1/(N+1)\}$ exhaust a full-probability event. Choose $N$ with probability greater than $\alpha$, and put $a=1/(N+1)>0$. By (1), $c_{\alpha,n}\ge a$ for all sufficiently large $n$.

## A positive-probability arrival tube

For every $\eta>0$,
$$
 \mathbb P\bigl(|\log j-\log\Gamma_j|<\eta\text{ for all }j\ge1\bigr)>0. \tag{2}
$$
Choose $0<\delta\le1/2$ so that $|r-1|\le\delta$ implies $|\log r|<\eta$. For $N\ge0$, consider the event
$$
 A_N=\{|\Gamma_k-k|\le(\delta/2)(N+k)\text{ for every }k\ge0\}.
$$
The strong law implies that almost every path belongs to some $A_N$: for large $k$ the error is bounded by $\delta k/2$, and a sufficiently large $N$ absorbs all finitely many earlier errors. Therefore some $A_N$ has positive probability. The same event applied to the sequence of increments after time $N$ has the same positive probability and is independent of the event that the first $N$ increments lie in $(1-\delta/4,1+\delta/4]$, also of positive probability. On their intersection, for $j\le N$ the cumulative error is at most $\delta j/4$. For $j=N+k$ it is at most $\delta N/4+(\delta/2)(N+k)\le\delta j$. Dividing by $j>0$ proves (2).

## An absolutely continuous alternative

Let $Q_\varepsilon(u)=u+\varepsilon\min(u,1-u)$ for $0\le u\le1$, with $0<\varepsilon\le1/2$. This is an increasing piecewise-linear bijection of $[0,1]$, with positive slopes $1+\varepsilon,1-\varepsilon$ and inverse
$$
 F_\varepsilon(x)=\max\left(\frac{x}{1+\varepsilon},\frac{x-\varepsilon}{1-\varepsilon}\right),\qquad 0\le x\le1,
$$
extended by zero and one outside. The uniform pushforward is therefore absolutely continuous and compactly supported. It is not log-concave. Indeed put $u_-=1/2-(1-\varepsilon)\varepsilon/2$ and $u_+=1/2+(1+\varepsilon)\varepsilon/2$. The image of $1/2$ is the midpoint of the two outer images, whereas $u_-u_+=1/4+\varepsilon^2/4+\varepsilon^4/4>1/4$. Taking logarithms gives a strict reversed concavity inequality at that midpoint.

For $0<u<1$,
$$
 0\le\log Q_\varepsilon(u)-\log u\le\log(1+\varepsilon)\le\varepsilon.
$$
This choice makes the alternative's empirical log-ordinates uniformly comparable to the single concave function $\log x$. Couple its order statistics by $X_{j:n}=Q_\varepsilon(U_{j,n})$. Since the samples have distinct nodes, all sample log-ordinates differ from $\log X_{j:n}$ in absolute value by at most
$$
 R_n=\varepsilon+\eta+|\log(\Gamma_{n+1}/n)|
$$
on the event in (2), where $\eta$ bounds the arrival errors. Indeed $\log(j/n)-\log U_{j,n}=e_j+\log(\Gamma_{n+1}/n)$. Concavity of $\log x$ shows that the chord discrepancy is at most $2R_n$; hence $d_n\le2M R_n$.

Set $\varepsilon=\eta=\min(1/4,a/[16(M+1)])$. The strong law gives $\log(\Gamma_{n+1}/n)\to0$, so on the positive-probability event (2), eventually $d_n\le6M\varepsilon<a\le c_{\alpha,n}$. By dominated convergence applied to the intersection of this event with the acceptance event (or Fatou's lemma), the acceptance probabilities have a strictly positive lower limit. In particular the rejection probabilities have upper limit strictly below one.

## Vanishing weights

Suppose now $w_{j,n}=w(j/n)$, where $w$ is continuous and nonnegative on $[0,1]$, positive on $(0,1]$, and $w(0)=0$. Let $M=\max w$. Work on an arrival path where the errors tend to zero. For $j\le\delta n$, the weighted discrepancy is at most $2K\sup_{0\le u\le\delta}w(u)$. For $j\ge\delta n$, and $i<j<k\le n$, the coefficient of the early error $e_i$ is
$$
 1-t=\frac{x_k-x_j}{x_k-x_i}.
$$
Fix a tail index $N$ with $|e_\ell|\le\eta$ for all $\ell\ge N$. If $i\ge N$, all three errors are at most $\eta$. If $i<N$ the numerator is at most $\log(1/\delta)+2K$, whereas the denominator is at least $x_j-x_{N+1}\ge\log j-K-x_{N+1}$, which tends uniformly to infinity when $j\ge\delta n$. Thus for large enough $n$ the early-error contribution is at most $\eta$, and the other two contributions are also at most $\eta$ each. The weighted late gap is at most $3M\eta$. Since $\eta>0$ and $\delta>0$ may be chosen arbitrarily small, $B_n\to0$ almost surely. Its tail probabilities above each positive threshold tend to zero, so (1) and nonnegativity give $c_{\alpha,n}\to0$.

Let $F$ be any continuous non-log-concave CDF (the argument in fact allows support anywhere on the real line). Failure of the multiplicative CDF concavity inequality forces both endpoint values to be positive, since otherwise the right-hand side is zero. There exist $a<b<c$, $P_1=F(a)>0$, $P_2=F(b)$, $P_3=F(c)$ with strict chord gap
$$
 (1-t)\log P_1+t\log P_3-\log P_2>0,\qquad t=(b-a)/(c-a).
$$
Monotonicity forces $P_1\le P_2<P_3\le1$; if the middle and upper levels coincided the gap could not be positive. By continuity of the logarithm, choose three fractions $0<r_1<P_1\le P_2<r_2<r_3<P_3\le1$, close enough to the original levels that
$$
 g=(1-t)\log r_1+t\log r_3-\log r_2>0.
$$
For example use $r_1=P_1-h,r_2=P_2+h,r_3=P_3-h$ for sufficiently small $h>0$.

For $0<u<1$ choose a point $q(u)$ with $F(q(u))=u$, which exists by continuity and the two limits of the CDF. Monotonicity makes any such selection strictly increasing on $(0,1)$, hence measurable there. Its uniform pushforward is $F$: for each real $z$, the preimage of $(-\infty,z]$ contains $(0,F(z))$ and is contained in $(0,F(z)]$ within $(0,1)$; the endpoints are null. Thus applying $q$ to uniform order statistics gives the correct ordered sample law, irrespective of flat intervals in $F$.

Take ranks $i_n=\lfloor r_1 n\rfloor,j_n=\lfloor r_2 n\rfloor,k_n=\lfloor r_3 n\rfloor$. They are eventually distinct valid ranks; the rank fractions converge to the corresponding $r_l$. The strong law also gives $U_{i_n,n}\to r_1,U_{j_n,n}\to r_2,U_{k_n,n}\to r_3$ because each rank tends to infinity and $\Gamma_{n+1}/n\to1$. Hence for large $n$ their $q$-images $x,y,z$ satisfy $x<a,b<y,z<c$, with $x<y<z$. In this situation $(y-x)/(z-x)\ge(b-a)/(c-a)$ by comparison: $(y-x)/(z-x)\ge(b-x)/(z-x)\ge(b-x)/(c-x)\ge(b-a)/(c-a)$, since $x<a<b<y<z<c$. The empirical log ranks increase with rank, so the chord discrepancy is at least the chord using the fixed coefficient $t$, and these fixed-coefficient gaps tend to $g>0$. This argument neither requires a continuous quantile function nor bounded support.

The weight at $j_n$ converges to $w(r_2)>0$, so eventually the weighted gap is greater than $w(r_2)g/4>0$. The cutoff tends to zero, hence eventual rejection holds on almost every coupled path. Since each $n$ has the correct sample law, the actual rejection probabilities tend to one.

If $w(0)>0$, compactness supplies a strictly positive minimum and a finite maximum, so the compact counterexample above applies. In particular $w=1$ (Table 1) is inconsistent, while Table 2's $w(u)=\min(1,-1/\log u)$ has continuous extensions $w(0)=0,w(1)=1$ and is consistent on continuous distributions. Indeed the latter weight in [7, Table 2, p. 15] can be written as $1/\max(1,-\log u)$ for $u>0$, including $u=1$.

## Atoms

With masses $1/2$ at each of 1 and 2, the log-CDF has a strict chord violation at $1,3/2,2$, but every sample has at most two distinct abscissae. The tie-aware test statistic is zero for all admissible weights. The nonnegative source cutoff therefore never permits rejection (for $n\ge3$). This gives an elementary negative answer over the unrestricted life-distribution class, separate from the continuous result.
□

## Related work and scope
The fixed-$p$ consistency theorem in [7, Theorem 3.5, proof pp. 26–27] uses a strict population chord and empirical convergence, and the proof of Theorem 4.1 gives the inverse null transformation. Tables 1–3 and 5 record differing critical-value trends and weak power of the unweighted test. The common exponential representation [2] controls the limiting cutoff; the asymmetric rank approximation above avoids a possible ambiguity at plateaus. Lando, Arab and Oliveira [4, Theorem 18, Eq. (16)], pp. 16–17 of the [author preprint](https://www.mat.uc.pt/preprints/ps/p2032.pdf), treat a different increasing-odds-rate convex-minorant statistic and take a trimming parameter to zero *after* the sample-size limit; its untrimmed limit discussion is on p. 18. It does not answer the exact log-CDF test. Dümbgen and Rufibach [3] analyze density estimation, Arab, Lando and Oliveira [1] study expected order statistics and shape estimators, and Levi, Perakis and Uichanco [5] cite the source in a newsvendor application. Sengupta [6] reviews log-concavity (full text unavailable). None of the checked works supplies the present classification; we make no firstness claim. No claim is made for the separate TTF test.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/2e4883c19d46d819a585066798d037bf6318d592/results/probability-and-statistics/sengupta-paul-log-cdf-test-consistency/lean) uses actual probability measures, independent samples and their sorting laws, the tie-aware finite chord statistic, the actual null CDF and lower quantiles, and actual rejection probabilities. Two established results appear as explicit typed premises: the normalized exponential representation of uniform order statistics [2, Theorem 6.6(d)] and the finite fixed-sample-size cutoff limit [7, Theorem 4.1]. The finite-node chord model is identified with the source LCM statistic by [7, Lemma 2.1 and Remark 3.1]; the fixed-$n$ cutoff justification and this LCM identification are explained mathematically in the text, not claimed as separate Lean proofs. The positivity and vanishing of the cutoff as the sample size varies, the compact absolutely continuous counterexample, consistency for all continuous non-log-concave life distributions with vanishing continuous rank weights, Table 2 and the atomic obstruction are verified in this model. All forty modules were independently replayed and the 178 Main axiom reports contain only standard Lean axioms, with the two results as typed premises.

## AI Usage
OpenAI Dot developed the proof, revised the counterexample and limiting arguments, and led the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI review covered the sources, proof, formal correspondence and replay. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/eb3fe3ed9b1115f0dc791d16b292cdeb59fbe52c/results/probability-and-statistics/sengupta-paul-log-cdf-test-consistency/note.pdf) used a smooth quantile perturbation and a maximal inequality. This revision gives a two-slope quantile, uses the strong law and prefix–tail independence, handles flat CDF regions by perturbing ranks, makes the exact cutoff convention explicit and adds formal verification. The results are unchanged.

## References

1. Idir Arab, Tommaso Lando, and Paulo Eduardo Oliveira. Inequalities and bounds for expected order statistics from transform-ordered families. *Journal of Applied Probability*, 62(3):1216–1234, 2025.
   [doi:10.1017/jpr.2024.121](https://doi.org/10.1017/jpr.2024.121)

2. Anirban DasGupta. *Probability for Statistics and Machine Learning: Fundamentals and Advanced Topics*. Springer, 2011.
   [doi:10.1007/978-1-4419-9634-3](https://doi.org/10.1007/978-1-4419-9634-3)

3. Lutz Dümbgen and Kaspar Rufibach. Maximum likelihood estimation of a log-concave density and its distribution function: Basic properties and uniform consistency. *Bernoulli*, 15(1):40–68, 2009.
   [doi:10.3150/08-BEJ141](https://doi.org/10.3150/08-BEJ141)

4. Tommaso Lando, Idir Arab, and Paulo Eduardo Oliveira. Properties of increasing odds rate distributions with a statistical application. *Journal of Statistical Planning and Inference*, 221:313–325, 2022.
   [doi:10.1016/j.jspi.2022.05.004](https://doi.org/10.1016/j.jspi.2022.05.004)

5. Retsef Levi, Georgia Perakis, and Joline Uichanco. The data-driven newsvendor problem: New bounds and insights. *Operations Research*, 63(6):1294–1306, 2015.
   [doi:10.1287/opre.2015.1422](https://doi.org/10.1287/opre.2015.1422)

6. Debasis Sengupta. Concave and log-concave distributions. In *Encyclopedia of Statistical Sciences*. Wiley, 2006.
   [doi:10.1002/0471667196.ess3130](https://doi.org/10.1002/0471667196.ess3130)

7. Debasis Sengupta and Debashis Paul. [Some tests for log-concavity of life distributions](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf). Circulated preprint, 2005.
