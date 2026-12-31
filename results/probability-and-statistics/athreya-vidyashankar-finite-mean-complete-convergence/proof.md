# Complete convergence of branching-process generation ratios under a finite mean (1993)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 29 December 2026; revised 31 December 2026

## Abstract

Athreya and Vidyashankar conjectured in 1993 that the generation ratios of a supercritical Galton–Watson process converge completely to the offspring mean under a finite first moment alone. We prove this conjecture by bounding the expected number of visits to each multiplicative population interval, uniformly over the initial population. Combined with a summable envelope for independent reproduction rows, this gives a finite expected number of deviations. In fact, the number of within-generation maximal deviations has a uniformly bounded positive exponential moment. The result also holds in the presence of possible extinction, with deviations counted only in generations having positive population.

Let $(Z_n)_{n\ge0}$ be a Galton–Watson process with offspring distribution $(p_j)_{j\ge0}$ and mean $m>1$. In Remark 2 of [their 1993 chapter](https://doi.org/10.1007/978-1-4615-7909-0_2), Athreya and Vidyashankar ask
whether their complete-convergence assertion holds under the sole
moment condition $1<m<\infty$.

**Question.**
If $p_0=0$ and $Z_0=1$, is

$$
\sum_{n\ge0}\mathbb P(Z_{n+1}/Z_n-m\in A)<\infty
$$

for every Borel set $A\subseteq\mathbb R\setminus(-\varepsilon,\varepsilon)$,
where $\varepsilon>0$?
[author manuscript, pp. 8–9](https://static1.squarespace.com/static/5a11ce5b6f4ca3591b471bf2/t/5f53ee866993cf0a0fa5c5f0/1599336071035/Large%2Bdeviation%2Bresults%2Bfor%2Bbranching%2Bprocesses_AV.pdf#page=6) (paraphrased).

The last conjectural sentence in the available manuscript omits the
summation sign, but the preceding displayed series specifies complete
convergence. A population size can recur: if $p_1>0$, all $k$
individuals can each have one child. The displayed comparison on
manuscript p. 9 counts each population size once. We instead bound
the expected number of visits to a whole population interval. This
also permits an extension to possible extinction.

Let $X$ be a nonnegative integer-valued random variable with $1<m=\mathbb E X<\infty$. Let $X_{n,i}$, $n\ge0,i\ge1$, be independent copies of $X$, and define

$$
Z_0=z,\qquad Z_{n+1}=\sum_{i=1}^{Z_n}X_{n,i}
$$

for a deterministic integer $z\ge0$, with the empty sum equal to zero. Write $\mathbb P_z,\mathbb E_z$ for the corresponding probability and expectation. For $\varepsilon>0$, let

$$
B_{n,\varepsilon}=\left\{Z_n>0,\ 
\max_{1\le h\le Z_n}\left|\sum_{i=1}^h(X_{n,i}-m)\right|>
\varepsilon Z_n\right\},
\qquad
N_\varepsilon=\sum_{n\ge0}\mathbf 1_{B_{n,\varepsilon}}.
$$

At $Z_n=0$ the event is defined to be empty.

**Theorem 1.**
For every $\varepsilon>0$, there is $\theta>0$, depending only on $\varepsilon$ and the offspring law, such that

$$
\sup_{z\ge0}\mathbb E_z e^{\theta N_\varepsilon}\le2.
$$

In particular,

$$
\sup_{z\ge0}\sum_{n\ge0}
\mathbb P_z\!\left(Z_n>0,\ \left|Z_{n+1}/Z_n-m\right|>\varepsilon\right)<\infty,
$$

where the ratio is evaluated only on $Z_n>0$.
Moreover, the sum of the probabilities of $B_{n,\varepsilon}$ is
uniformly finite over all $z\ge0$, and the displayed
ratio series remains uniformly finite for $z\ge1$ when each
probability is conditional on $Z_n>0$.

Taking $p_0=0$ and $z=1$ answers the original question: for a set $A$ separated from zero by $\varepsilon$, the population is positive almost surely at every time, and we use the unconditional ratio series with threshold $\varepsilon/2$. The extinction extension counts only generations with positive population. 

**Proof.**
*Visits to population intervals.*
Choose $1<r<\min(m,2)$. By monotone convergence there is a positive
integer $L$ such that $U=\min(X,L)$ has mean $\mu>r$.
Hoeffding's inequality [Hoeffding (1963), Theorem 2](https://doi.org/10.1080/01621459.1963.10500830), applied to
the lower tail of the independent bounded $U_i$, gives

$$
\mathbb P_k(Z_1<rk)\le
\mathbb P\!\left(\sum_{i=1}^k U_i<rk\right)\le \rho^k,
\qquad
\rho=\exp\left(-\frac{2(\mu-r)^2}{L^2}\right)<1 .
$$

Here $k\ge1$. On each good transition $Z_{s+1}\ge r Z_s$, the
positive integer population increases by at least one. For any
finite horizon, decompose the failure event by the first time $s$
that a transition is not good. Before that time the population is
at least $k+s$, so the total failure probability is at most
$\sum_{s\ge0}\rho^{k+s}=\rho^k/(1-\rho)$.
Choose $K$ so that this is at most $1/2$ for all $k\ge K$.

There is therefore a uniform $\delta>0$ such that from every
positive integer population the probability that all transitions
up to any finite horizon are good is at least $\delta$.
For $k\ge K$ we have just proved this. For each of the finitely
many $1\le k<K$, choose an offspring value $a\ge2$ of positive
probability and an integer $t_k$ with $ka^{t_k}\ge K$.
The event that every individual has $a$ children during these
first $t_k$ generations has a positive probability $d_k$ and all
its transitions are good since $a>r$. For a shorter horizon the
corresponding prefix has probability at least $d_k$; for a longer
horizon the good continuation has conditional probability at
least $1/2$. Take $\delta$ to be the minimum of $1/2$ and the
finitely many $d_k/2$.

For $j\ge0$ put

$$
 I_j=\{k\in\mathbb Z_{>0}:r^j\le k<r^{j+1}\},\qquad
 V_j=\sum_{n\ge0} \mathbf1_{\{Z_n\in I_j\}}.
$$

Given a visit at a time $s$ within a finite horizon $T$, the
probability of a good continuation through $T$ is at least
$\delta$. Such a continuation leaves $I_j$ at the next time and
cannot reenter it. Thus the probability that $s$ is the last
visit before or at $T$ is at least
$\delta\mathbb P_z(Z_s\in I_j)$.
These last-visit events are disjoint, and their probabilities
sum to at most one. Letting $T\to\infty$ gives

$$
\sup_{z\ge0}\mathbb E_z V_j\le\delta^{-1}.
\tag{1}
$$

Also, for all $z\ge1$ and all $n$, the good-path event implies
$\mathbb P_z(Z_n>0)\ge\delta$.

*A summable bound for reproduction rows.*

Put $Y=X-m$, $V=|Y|$, and let $Y_i$ be independent copies of $Y$. Define

$$
g_\varepsilon(k)
=\mathbb P\!\left(\max_{1\le h\le k}\left|\sum_{i=1}^hY_i\right|>
\varepsilon k\right),\qquad k\ge1.
$$

We show that $\sum_{j\ge0}\sup_{k\in I_j}g_\varepsilon(k)<\infty$. The supremum over an empty interval is zero.

For every $j$ put $Y^{(j)}=Y\mathbf1_{\{V\le r^j\}}$ and $\mu_j=\mathbb E Y^{(j)}$. Since $\mathbb E Y=0$ and $\mathbb E|Y|<\infty$, choose $J$ such that $|\mu_j|\le\varepsilon/2$ for all $j\ge J$. If none of the first $k$ samples exceeds $r^j$ in absolute value, the original and truncated partial sums coincide. The centering correction at any $h\le k$ has absolute value at most $\varepsilon k/2$. The union bound and Kolmogorov's maximal inequality for the
independent centered truncated variables give, for $k\in I_j$, $j\ge J$,

$$
\begin{aligned}
g_\varepsilon(k)
&\le k\mathbb P(V>r^j)+
\frac{4\,\operatorname{Var}(Y^{(j)})}{\varepsilon^2 k}\\
&\le r^{j+1}\mathbb P(V>r^j)+
\frac{4}{\varepsilon^2}r^{-j}\mathbb E[V^2\mathbf1_{\{V\le r^j\}}].
\end{aligned}
$$

For $v\ge0$, ordinary geometric summation gives

$$
\sum_{j\ge0}r^{j+1}\mathbf1_{\{v>r^j\}}
\le\frac{r^2}{r-1}v,\qquad
\sum_{j\ge0}r^{-j}v^2\mathbf1_{\{v\le r^j\}}
\le\frac r{r-1}v.
$$

For the first inequality sum up to the largest exponent with $r^j<v$; for the second begin at the smallest with $r^j\ge v$, using $v^2\le v$ if $v\le1$. Tonelli's theorem and $\mathbb E V<\infty$ now prove the claimed summability. This is the classical geometric-row truncation mechanism of
[Asmussen and Kurtz (1980)](https://doi.org/10.1214/aop/1176994835); [Nerman (1981)](https://doi.org/10.1007/BF00534830), with a bound uniform over each
interval.

*Complete convergence and the exponential moment.*

Let $\mathcal F_n$ be generated by the initial population and all offspring rows with indices $0,\ldots,n-1$. The population $Z_n$ is $\mathcal F_n$-measurable, the next reproduction row is independent of $\mathcal F_n$, and $B_{n,\varepsilon}$ is $\mathcal F_{n+1}$-measurable. Thus its conditional probability given $\mathcal F_n$ is $g_\varepsilon(Z_n)$ on $Z_n>0$ and zero otherwise. By the preceding two estimates,

$$
\begin{aligned}
\mathbb E_z N_\varepsilon
&=\sum_{n\ge0}\mathbb E_z[\mathbf1_{\{Z_n>0\}}g_\varepsilon(Z_n)]\\
&\le\sum_{j\ge0}\left(\sup_{k\in I_j}g_\varepsilon(k)\right)\mathbb E_z V_j\\
&\le\delta^{-1}\sum_{j\ge0}\sup_{k\in I_j}g_\varepsilon(k)=:M_\varepsilon<\infty.
\end{aligned}
$$

Here the first conditional expectation is understood as zero at $Z_n=0$. The bound is uniform in $z$, and proves complete convergence.

To obtain the exponential moment without any stopping-time
approximation, fix $\varepsilon$ and write $g(0)=0$,
$g(k)=g_\varepsilon(k)$ for $k>0$. On nonnegative functions put

$$
 (Pf)(k)=\mathbb E_k f(Z_1),\qquad
 (Df)(k)=\mathbb E_k[\mathbf1_{B_{0,\varepsilon}} f(Z_1)] .
$$

Then $P1=1$, $D1=g$, and the expected count of marks over
the first $T$ steps is $R_T=\sum_{s=0}^{T-1}P^s g$.
The preceding estimate proves $R_T\le M_\varepsilon$ for all $T$.
Let $t=[2(M_\varepsilon+1)]^{-1}>0$ and

$$
 F_T(k)=\mathbb E_k\prod_{s=0}^{T-1}
 (1+t\mathbf1_{B_{s,\varepsilon}}).
$$

Fresh reproduction rows give $F_{T+1}=(P+tD)F_T$ and $F_0=1$.
Inductively,

$$
 F_T\le1+2t R_T\le2 .
\tag{2}
$$

Indeed, if both inequalities hold for $T$, positivity of
the two kernels yields

$$
\begin{aligned}
 F_{T+1}&\le P(1+2tR_T)+2tD1\\
 &=1+2t(PR_T+g)=1+2tR_{T+1}\le2.
\end{aligned}
$$

This does not require the mark to be independent of the next
population. With $\theta=\log(1+t)>0$, monotone convergence
in (2) proves the stated exponential moment, including when
$N_\varepsilon$ is initially allowed to be infinite.

The full-row deviation is among the prefix deviations defining
$B_{n,\varepsilon}$, so the ratio series is bounded by the
expected count $M_\varepsilon$. Dividing its terms by
$\mathbb P_z(Z_n>0)\ge\delta$ yields the conditional ratio
series bound $M_\varepsilon/\delta$ for $z\ge1$.
$\square$

## Relation to earlier work

[Asmussen and Kurtz (1980)](https://doi.org/10.1214/aop/1176994835) establish the classical complete-convergence mechanism for deterministic geometrically growing sample sizes, and [Nerman (1981), Propositions 4.1 and 4.3](https://doi.org/10.1007/BF00534830) treats related deterministic lengths and conditional summability in branching processes. Conditional summability almost surely does not by itself imply its expectation is finite. The uniform occupation estimate (1) supplies the required expectation bound.

[Athreya’s 1994 single-type paper](https://doi.org/10.1214/aoap/1177004971) gives large-deviation rates. [Rouault (2000), Theorem 4.1](https://www.math.bas.bg/pliska/Pliska-13/Pliska-13-2000-015-038.pdf) reproduces the relevant estimate under a higher moment assumption, and [Ney and Vidyashankar (2003), p. 476](https://doi.org/10.1214/aoap/1050689589) explicitly describe the 1994 reduction to a finite higher moment and discuss weakening this to the first moment. Although we were unable to inspect the full 1994 article, the directly quoted rate theorem does not settle the finite-mean complete-convergence question. The subsequent manuscript of
[Kuelbs and Vidyashankar (2008), Theorem 2 and Lemma 5, pp. 7, 16](https://mason.gmu.edu/~avidyash/Submitted_Memoirs-05-10-2008_changes.pdf)
proves complete convergence of multigeneration reproduction-row
maxima under additional moment conditions; its truncation
estimate already uses the finite first moment alone.
Our uniform expected-occupation argument removes the additional
moment requirements in the fixed single-row case, and the
marked kernel gives the exponential count bound. Related asymptotics in [He (2016)](https://doi.org/10.1017/apr.2016.22) require additional tail or
moment assumptions. The recent work of [González et al. (2026), Sections 2.2–2.3](https://arxiv.org/abs/2609.23696v2) studies controlled
branching processes and rate estimates, with higher-moment or
exponential-kernel assumptions in the corresponding transfer
bounds. Our result concerns only Remark 2 of [Athreya and Vidyashankar (1993)](https://doi.org/10.1007/978-1-4615-7909-0_2),
not the separate rate or multitype questions; it gives no
exponential decay rate in the generation index.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/cf2b20295f71c2ac4d961cf9a8c034f3eb6de033/results/probability-and-statistics/athreya-vidyashankar-finite-mean-complete-convergence/lean) verifies the exact original Borel-set
assertion and all conclusions of the theorem, with the actual
offspring distribution and iid reproduction array, including
measurability and monotone convergence. Its sole additional
parameter comprises two classical bounded iid concentration
inequalities: Hoeffding's one-sided inequality and Kolmogorov's
maximal inequality. For the latter, partition by the first
crossing of a positive threshold $u$ by the absolute centered
partial sums. On each crossing event the remaining independent
summands have zero mean; hence the contribution to the terminal
second moment is at least $u^2$ times the event probability.
Summing gives the maximal inequality used above.
Both inequalities enter only for bounded truncations, not
through a variance assumption on the offspring law.
The finite-row product law, current/future row factorization,
and marked-path identities are checked, not assumed as extra
branching-process theorems. All nineteen modules were
independently replayed with Lean 4.33.1 and Mathlib.

## AI Usage
OpenAI Dot developed the proof and its formalization.

## AI Reviewers
Separate AI research and formalization reviewers checked the
mathematical proof, exact scope and established inputs. The
independent Lean replay checked all nineteen modules and their
reported axioms.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/athreya-vidyashankar-finite-mean-complete-convergence/note.pdf)
used a strong Markov occupation argument and stopping-time blocks
for the exponential moment. The present proof uses finite-horizon
last visits and a marked-kernel induction, matching the independently
checked argument and making the uniform bound explicit. The
original question and main conclusions are unchanged.

## References

See [bibliography](refs.bib).
