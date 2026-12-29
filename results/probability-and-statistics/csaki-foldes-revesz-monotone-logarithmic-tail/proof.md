# An increasing-threshold counterexample to the almost-sure logarithmic tail average (1993)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Problem and result

Csáki, Földes and Révész ([1993, p. 335, (4.5)–(4.6)](https://link.springer.com/content/pdf/10.1007/BF01195069.pdf#page=15)) ask if, for $S_k$ a sum of independent identically distributed centered random variables, a positive deterministic threshold $a_k$ with $\mathbb P(S_k>a_k\ \text{i.o.})=1$ entails


$$
\frac1{\log n}\sum_{k=1}^n
     \frac{\mathbf 1_{\{S_k>a_k\}}}{k\mathbb P(S_k>a_k)}
 \longrightarrow 1\quad\text{a.s.}
$$


Their Theorem 2.3 assumes bounded density, finite third moment, and an interval containing zero, together with a probability summability condition (2.12). Theorem 2.5 gives a corresponding result under another probability condition (2.16). They note that the case $a_k=C\sqrt{k}$ follows from the usual almost-sure central limit theorem. We give a counterexample that retains the moment and density assumptions and even strengthens both numerical summability conditions.

**Theorem.** Let $X_1,X_2,\ldots$ be independent standard Gaussian random variables and $S_k=\sum_{i=1}^kX_i$. There exists a strictly increasing positive sequence $a_k\to\infty$, with $a_k=O(\sqrt{k\log\log k})$, such that, writing $p_k=\mathbb P(S_k>a_k)$,


$$
\sum_{k\ge1}\frac{1}{k^2p_k}<\infty,\qquad
 \sum_{k\ge1}\frac{\log k}{k^{3/2}p_k}<\infty,
$$


while


$$
\mathbb P(S_k>a_k\ \text{infinitely often})=1,\qquad
 \lim_{n\to\infty}\frac1{\log n}
 \sum_{k=1}^n\frac{\mathbf 1_{\{S_k>a_k\}}}{kp_k}=0
 \quad\text{a.s.}
$$



## Proof

All logarithms are natural. Define


$$
n_0=0,\qquad n_j=2^{\,2^{j^2}}\quad(j\ge1),\qquad
 g(k)=3\sqrt{k\log\log(k+e^e)}.
$$


On each block $n_{j-1}<k\le n_j$, put


$$
h_j(k)=\left(1+\frac{k}{4n_j}\right)\sqrt{n_j},
 \qquad a_k=\min\{g(k),h_j(k)\}.
$$


Both functions in the minimum are strictly increasing within a block. At its next boundary, $g$ increases and $h_{j+1}(n_j+1)\ge\sqrt{n_{j+1}}>\frac54\sqrt{n_j}\ge a_{n_j}$, so $a_k$ is strictly increasing throughout. Both entries of the minimum tend to infinity, and the bound $a_k\le g(k)$ gives the required growth estimate. At the endpoint of every sufficiently large block, $a_{n_j}=\frac54\sqrt{n_j}$.

### The probability sums
Let $\overline\Phi(x)$ be the standard Gaussian upper tail. Integration of the Gaussian density on $[x,x+(1+x)^{-1}]$ gives $\overline\Phi(x)\ge c\,e^{-x^2/2}/(1+x)$, $x\ge0$, for an absolute $c>0$. Since $S_k/\sqrt{k}$ is standard Gaussian,


$$
p_k\ge \overline\Phi\bigl(3\sqrt{\log\log(k+e^e)}\bigr)
 \ge \frac{c'}{(1+\sqrt{\log\log(k+e^e)})(\log(k+e^e))^{9/2}}.
$$


Thus $p_k>0$ and $p_k^{-1}=O(k^{1/4})$, which makes both stated series finite.

### Infinitely many crossings
The block increments $D_j=S_{n_j}-S_{n_{j-1}}$ are independent Gaussian variables of variance $n_j-n_{j-1}$. For all sufficiently large $j$, the variance is at least $n_j/2$, so


$$
\mathbb P(D_j>2\sqrt{n_j})\ge\overline\Phi(2\sqrt2)>0.
$$


These events occur infinitely often almost surely by the second Borel–Cantelli lemma. On the other hand,


$$
\mathbb P(|S_{n_{j-1}}|>\tfrac12\sqrt{n_j})
 \le 4n_{j-1}/n_j.
$$


The right sides are summable, since $n_{j-1}/n_j=2^{\,2^{(j-1)^2}-2^{j^2}}$ for $j\ge2$. Hence almost surely, for infinitely many $j$,


$$
S_{n_j}>\tfrac32\sqrt{n_j}>a_{n_j}.
$$



### No crossings on the initial part of a block
For every $m\ge1$ and $x>0$,


$$
\mathbb P\bigl(\max_{k\le m} S_k\ge x\bigr)\le e^{-x^2/(2m)}.
$$


Indeed, apply the maximal inequality to the nonnegative martingale $\exp(tS_k-kt^2/2)$, with $t=x/m$; at a crossing time it is at least $\exp(tx-mt^2/2)$. A crossing of $g(k)$ on $2^r\le k<2^{r+1}$ therefore has probability at most


$$
\exp\bigl(-g(2^r)^2/(2\cdot2^{r+1})\bigr)
   =\bigl(\log(2^r+e^e)\bigr)^{-9/4}.
$$


This bound is summable in $r$, so almost surely $S_k\le g(k)$ for every sufficiently large $k$.

For $j\ge2$, let $m_j=\lfloor n_j/j^4\rfloor$. For all sufficiently large $j$, $n_{j-1}<m_j<n_j$. By Kolmogorov's maximal inequality,


$$
\mathbb P\bigl(\max_{k\le m_j}|S_k|\ge\sqrt{n_j}\bigr)
 \le m_j/n_j\le j^{-4}.
$$


It follows from Borel--Cantelli that almost surely, for all sufficiently large $j$, $S_k\le h_j(k)$ whenever $k\le m_j$. Combining the two estimates shows that almost surely


$$
S_k\le a_k \quad(n_{j-1}<k\le m_j)
$$


for all sufficiently large $j$.

### The full logarithmic average
Write


$$
T_n=\sum_{k=1}^n\frac{\mathbf1_{\{S_k>a_k\}}}{kp_k},
 \qquad R_j=\sum_{k=m_j+1}^{n_j}\frac{\mathbf1_{\{S_k>a_k\}}}{kp_k}.
$$


The expectation of each nonnegative summand is $1/k$. Thus
$\mathbb E T_n\le1+\log n$ and


$$
\mathbb E R_j\le \log(n_j/m_j)\le\log(2j^4)
$$


for all sufficiently large $j$. Using $\log n_j=(\log2)2^{j^2}$, we have


$$
\sum_{j\ge2}\frac{\mathbb E T_{n_{j-1}}+\mathbb E R_j}{\log n_j}<\infty.
$$


For the first numerator the normalized bound is $O(2^{-2j+1}+2^{-j^2})$; for the second it is $O((1+\log j)2^{-j^2})$. Tonelli's theorem gives $(T_{n_{j-1}}+R_j)/\log n_j\to0$ almost surely. By the preceding no-crossing result, $T_{n_j}=T_{n_{j-1}}+R_j$ eventually almost surely. Hence $T_{n_j}/\log n_j\to0$.

For $n$ in block $j$, almost surely, for all sufficiently large $j$, if $n\le m_j$ then


$$
0\le \frac{T_n}{\log n}
 \le\frac{T_{n_{j-1}}}{\log n_{j-1}}\longrightarrow0;
$$


if $n>m_j$, then


$$
0\le\frac{T_n}{\log n}
 \le\frac{T_{n_j}}{\log n_j}\frac{\log n_j}{\log m_j}
 \longrightarrow0,
$$


since $\log m_j\ge\log n_j-\log(2j^4)$. This proves the claimed limit for all $n$.

## Related work and scope

The original fixed-multiple threshold result and the centered-interval theorems ([1993](https://doi.org/10.1007/BF01195069), [2005](https://doi.org/10.1007/s10998-005-0006-8)) are not new here. Horváth and Khoshnevisan ([1995, Theorem 1.2](https://doi.org/10.1016/0304-4149(95)00021-X)) answered the separate local-rate question for visits to a fixed lattice point, using a strong approximation and generalized weights. Berkes and Horváth ([1996](https://doi.org/10.1016/S0167-7152(96)00004-1)) studied intervals shrinking around zero on the standard-deviation scale. Szabłowski ([arXiv:1611.03395v2, §3.2.3](https://arxiv.org/pdf/1611.03395v2#page=71)) describes his earlier generalized logarithmic and Riesz means. The general almost-sure weak-limit theorem of Berkes and Csáki ([2001](https://doi.org/10.1016/S0304-4149(01)00078-3)) does not give the present time-dependent, inverse-tail-probability normalization; its cited counterexample concerns a different, non-identically distributed setting. The counterexample above alters the one-sided threshold while leaving the increments Gaussian and the stated numerical summability conditions intact. In particular, although the expectation of the normalized sum tends to one, its almost-sure limit is zero, so these normalized sums are not uniformly integrable. Only the implication (4.5)--(4.6) is addressed; no result on the other questions of §4 is asserted.

The original equations and their context are available in the linked publisher's indexed text; the PDF binary was not accessible during the source check. The cited 1996 full paper and the 1997 chapter of Szabłowski were not accessible; their available descriptions and the later author survey concern distinct settings.

## AI Usage

OpenAI Dot developed the construction and proof.

## AI Reviewers

An independent OpenAI Dot research agent verified the mathematics, source and scoped priority comparison.
