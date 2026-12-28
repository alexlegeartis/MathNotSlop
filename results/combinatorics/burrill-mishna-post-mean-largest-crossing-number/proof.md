# The mean largest crossing number of random permutations (2009)

## Question and result

> **Paraphrase.** What is the average largest crossing number of a uniform random permutation? [Burrill, Mishna and Post (2009), Section 3.1](https://arxiv.org/pdf/0912.0239v1#page=5).

Burrill, Mishna and Post asked in Section 3.1 of [their 2009 preprint](https://arxiv.org/pdf/0912.0239v1#page=5), repeated in the [FPSAC 2010 article](https://dmtcs.episciences.org/articles/2873/download#page=6), about the distribution, or simply the average, of the largest crossing number of a uniform permutation. Their subsequent [2010 poster](https://linux.bucknell.edu/~pm040/Slides/Mishna.pdf) conjectures the mean is asymptotic to $(7/10)n^{\sqrt3/\pi}$. This statistic measures the largest mutually crossing collection, not the total number of crossing pairs.

For a permutation $\sigma$ of $[n]$, an upper crossing of size $k$ satisfies
$$a_1<\cdots<a_k\le \sigma(a_1)<\cdots<\sigma(a_k),$$
and a lower crossing satisfies
$$\sigma(a_1)<\cdots<\sigma(a_k)<a_1<\cdots<a_k.$$
The published definition allows equality in the middle of the upper condition; the earlier version's display is strict there. Both conventions have the same asymptotic.

**Theorem.** For a uniform random permutation, the largest crossing number $C_n$ satisfies $C_n/\sqrt n\to1$ in probability and in every fixed finite $L^p$, $1\le p<\infty$. In particular,
$$\mathbb E C_n=(1+o(1))\sqrt n.$$
The same holds for the largest nesting number. Since $\sqrt3/\pi>1/2$, the mean is asymptotically smaller than the expression proposed in the 2010 poster.

## Proof

**Rectangles.** Represent $\sigma$ by points $(i,\sigma(i))$. For each integer cut $0\le t\le n$, use the rectangles
$$R_t^+=[1,t]\times[t+1,n],\qquad R_t^-=[t+1,n]\times[1,t]$$
with integer intervals. Write $L(R)$ for the maximum size of a strictly increasing chain of permutation points in $R$, and let
$$C_n^0=\max_{0\le t\le n}\max\{L(R_t^+),L(R_t^-)\}.$$
These chains describe exactly the strictly separated upper and lower crossings. A non-strictly separated enhanced upper crossing must satisfy $a_k=\sigma(a_1)$; deleting the arc with that target gives a strictly separated crossing (or the empty set). Thus $C_n^0\le C_n\le C_n^0+1$.

**Fixed rectangles.** Suppose $R_n=A_n\times B_n$ and $|A_n|/n\to a>0$, $|B_n|/n\to b>0$. The number $N$ of permutation points in this rectangle is hypergeometric, with mean $|A_n||B_n|/n$ and variance at most $n$, hence $N/n\to ab$ in probability. Conditional on the actual selected rows and columns, the matching between them is a uniform bijection by invariance under permutation of the selected column labels. Conditional on $N=m$, $L(R_n)$ therefore has the law of the longest increasing subsequence length $L_m$ of a uniform permutation in $S_m$. By the classical Ulam law of large numbers ([Baik–Deift–Johansson 1999](https://arxiv.org/abs/math/9810105) gives a stronger theorem), $L_m/\sqrt m\to2$ in probability. Since $N\to\infty$ in probability, conditioning gives $L(R_n)/\sqrt N\to2$ in probability, with an arbitrary value for $N=0$. Multiplying by $\sqrt{N/n}$ yields
$$L(R_n)/\sqrt n\longrightarrow2\sqrt{ab}$$
in probability.

**Uniformity over the cut.** The central upper rectangle $R_{\lfloor n/2\rfloor}^+$ has both limiting proportions $1/2$, giving the lower bound in probability.

Fix an integer $r\ge1$ and put $t_j=\lfloor jn/r\rfloor$ for $0\le j\le r$. When $t_j\le t\le t_{j+1}$, the rectangles $R_t^+$ and $R_t^-$ are contained respectively in
$$T_j^+=[1,t_{j+1}]\times[t_j+1,n],\qquad T_j^-=[t_j+1,n]\times[1,t_{j+1}].$$
The limiting row and column proportions of each such rectangle sum to $1+1/r$, and their product is therefore at most $(1+1/r)^2/4$. The fixed-rectangle limit and a finite union bound show
$$\mathbb P(C_n^0/\sqrt n>1+1/r+\varepsilon)\to0$$
for fixed $r$ and $\varepsilon>0$. Choosing $r$ sufficiently large before taking $n\to\infty$ establishes $C_n^0/\sqrt n\to1$ in probability. The enhanced-endpoint error is at most $1/\sqrt n$, so the same holds for $C_n$.

**Moment convergence.** Every crossing is an increasing subsequence of the original permutation, so $0\le C_n\le L_n$. For integers $1\le s\le n$, a fixed set of $s$ positions has increasing values with probability $1/s!$. Therefore
$$\mathbb P(L_n\ge s)\le {n\choose s}/s!\le(e^2n/s^2)^s.$$
The probability is zero for $s>n$. Taking $s=\lceil u\sqrt n\rceil$ for $u\ge2e$ gives
$$\mathbb P(C_n/\sqrt n>u)\le4^{-s}\le4^{-u}.$$
This uniform exponential tail gives uniform integrability of every fixed positive power. Convergence in probability implies the claimed $L^p$ convergence. The nesting assertion follows from Theorem 1 of Burrill–Mishna–Post, which proves crossing–nesting equidistribution.

## Related Work and scope

The classical Ulam subsequence law and the original crossing–nesting equidistribution are prior results. The new argument uses a finite mesh to control all possible cuts simultaneously. [Baik and Jenkins (2013)](https://arxiv.org/abs/1111.0269) obtained much finer asymptotics for maximal crossings and nestings of Poissonized random complete matchings, a different probability model. We answer the original average question and the subsequent explicit conjecture, not the distribution of centered fluctuations or the generating-function questions.

## AI Usage and independent review

OpenAI Dot developed the proof, checked sources and prepared exposition. A separate OpenAI Dot researcher independently reviewed the mathematical proof, exact original scope and accessible related literature. The priority assessment is limited to the sources checked.

