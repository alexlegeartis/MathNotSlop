# Sharp linear growth of maximal martingale differences for convex support functions (2007)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Abstract

For independent fair Bernoulli coordinates, the largest possible sum of squared maximal martingale differences of a support function of Euclidean unit vectors grows as $n/4+o(n)$. Explicit finite sets of nonnegative unit vectors attain the asymptotic constant $1/4$. This refutes the logarithmic bound proposed by Kontorovich in Conjecture 6.3.1 of his 2007 thesis, even in the product case specifically suggested there. The construction uses different positive-probability prefixes to expose different linear forms of the same support function.

## Original question

For a random vector $X=(X_1,\ldots,X_n)$, write


$$
V_i(f;y_1,\ldots,y_i)=
\mathbb E[f(X)\mid X_1=y_1,\ldots,X_i=y_i]-
\mathbb E[f(X)\mid X_1=y_1,\ldots,X_{i-1}=y_{i-1}]
$$


at a history of positive probability, with unconditional expectation for the second term when $i=1$. Let $\overline V_i(f)=\max_{y_1,\ldots,y_i}|V_i(f;y_1,\ldots,y_i)|$.

Kontorovich's [2007 thesis, Conjecture 6.3.1, p. 69, equations (6.4)–(6.5)](https://www.cs.bgu.ac.il/~karyeh/thesis.pdf#page=77) asks if for a support function


$$
f(x)=\sup_{w\in F}\langle w,x\rangle,\quad x\in[0,1]^n,\qquad F\subseteq\{w:\|w\|_2\le1\}
$$


with $F$ nonempty and countable, there is a universal $c>0$ such that


$$
\sum_{i=1}^{n}\overline V_i(f)^2\le c\log(n)\|\Delta_n\|_2^2.
$$


The upper-triangular conditional mixing matrix $\Delta_n$ has diagonal entries one and off-diagonal conditional suffix total variation coefficients. Its norm is the Euclidean operator norm. In particular $\Delta_n=I_n$ for independent fair Bernoulli inputs, a product case proposed explicitly in the thesis.

## Theorem

For the fixed law of independent fair Bernoulli inputs, let $M_n$ be the supremum of the sum of squared maximal differences over the stated support functions. Then


$$
M_n\le n/4,\qquad \lim_{n\to\infty} M_n/n=1/4.
$$


More precisely, for $r=\lceil\log_2n\rceil$, for all sufficiently large $n$,


$$
M_n\ge (n-2r^3)(1-1/r)/4.
$$


The lower bound uses finite sets of nonnegative unit vectors.

### Upper bound

Each coordinate coefficient of any $w\in F$ has absolute value at most one. Taking the supremum of the corresponding linear inequalities shows $|f(x)-f(x')|\le|x_i-x'_i|$ when $x,x'$ differ only in coordinate $i$.

Fix a past history, and let $a,b$ be the conditional expectations given the next bit $X_i=0,1$. Couple the independent future coordinates identically. The coordinate bound gives $|a-b|\le1$. The conditional expectation before revealing $X_i$ is $(a+b)/2$, so either jump has modulus at most $1/2$. Summing the squares of the maxima proves the upper bound.

### A simple linear lower bound

Let $n=2m$, with the first $m$ bits $s_1,\ldots,s_m$ called selectors and the remaining bits $x_1,\ldots,x_m$ called targets. Define


$$
f(s,x)=\max_{1\le j\le m}\left(\frac{\sqrt3}{2}s_j+\frac12 x_j\right).
$$


Every coefficient vector is a nonnegative unit vector. On the history $s_j=1,\ s_\ell=0$ for $\ell\ne j$, the $j$-th term is the unique maximum for all $x$, because $\sqrt3/2>1/2$. Its conditional expectation just before the target $x_j$ is revealed is $\sqrt3/2+1/4$; after $x_j=1$, it is $\sqrt3/2+1/2$. Thus $\overline V_{m+j}(f)\ge1/4$ for every $j$, and $M_{2m}\ge n/32$.

### Sharp constant

Put $k=2r^3$, $m=n-k>0$, and assume $n$ is large enough that $r\ge2$. Split the $k$ selector coordinates into $r$ pairs of disjoint blocks, each consisting of $r^2$ bits. Since $m\le2^r$, choose $m$ distinct length-$r$ binary words $u^{(j)}$. For each such word, form a selector pattern $s^{(j)}\in\{0,1\}^k$ with ones on the block chosen from each pair by the respective bit of $u^{(j)}$, and zeros in all other positions. Each pattern has $r^3$ ones, and different patterns have at most $r^3-r^2$ common ones.

Set $b=\sqrt{1-1/r}$. On the full continuous cube define


$$
L_j(s,x)=\frac1{r^2}\sum_{\ell=1}^k s_\ell^{(j)}s_\ell+b x_j,\qquad
f(s,x)=\max_{1\le j\le m} L_j(s,x).
$$


Each coefficient vector is nonnegative and has squared norm $r^3/r^4+b^2=1$. On its own selector history $s=s^{(j)}$ the term $L_j\ge r$, whereas every competing term is at most $r-1+b<r$. Therefore


$$
f(s^{(j)},x)=r+b x_j\qquad (x\in[0,1]^m).
$$


The history $s=s^{(j)}$, together with any preceding target values, has positive probability. Immediately before revealing $x_j$ the expectation is $r+b/2$; revealing $x_j=1$ gives $r+b$. Hence all target indices satisfy
$\overline V_{k+j}(f)\ge b/2$, so their squared jumps sum to at least


$$
\frac{m b^2}{4}=\frac{(n-2r^3)(1-1/r)}4.
$$


The result follows since $r\to\infty$ and $r^3/n\to0$.

The different maxima are attained at different histories. There is no claim of simultaneous large martingale increments along one path.

## Related work and scope

The original thesis Theorem 3.3.4 gives an order-$n$ bound via weighted Hamming Lipschitz estimates. Kontorovich and Ramanan, [2008, Theorem 7.5, §7.3](https://arxiv.org/abs/math/0609835v2), give individual-coordinate extremizers in the Hamming-Lipschitz class under Markov measures, using binary-additive representation functions. These may depend on the specified coordinate. The new construction gives a common Euclidean-normalized support function whose separate coordinatewise maxima are large at almost every index. Standard convex concentration, such as [Samson (2000)](https://doi.org/10.1214/aop/1019160125), remains valid. The sharp constant here concerns fair Bernoulli products alone.

## References

1. Leonid Kontorovich. *[Measure Concentration of Strongly Mixing Processes with Applications](https://www.cs.bgu.ac.il/~karyeh/thesis.pdf#page=77)*. Ph.D. thesis, Carnegie Mellon University, technical report CMU-ML-07-104, May 2007, Conjecture 6.3.1.
2. Leonid Kontorovich and Kavita Ramanan. Concentration inequalities for dependent random variables via the martingale method. *The Annals of Probability* 36(6) (2008), 2126–2158. [doi:10.1214/07-AOP384](https://doi.org/10.1214/07-AOP384), [arXiv:math/0609835v2](https://arxiv.org/abs/math/0609835v2).
3. Paul-Marie Samson. Concentration of measure inequalities for Markov chains and $\Phi$-mixing processes. *The Annals of Probability* 28(1) (2000), 416–461. [doi:10.1214/aop/1019160125](https://doi.org/10.1214/aop/1019160125).

## AI Usage

OpenAI Dot carried out the mathematical investigation, including the selector constructions and sharp bounds.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original conjecture, proof, and relevant literature. No formal proof-assistant verification is claimed.
