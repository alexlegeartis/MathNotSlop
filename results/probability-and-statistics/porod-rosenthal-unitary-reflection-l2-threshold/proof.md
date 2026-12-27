# The exact time to $L^2$ for random unitary reflections

**Alexey Kravatskiy** · 25 December 2026, revised 27 December 2026

Research led by OpenAI Dot. Revision and Lean proof by OpenAI Codex (GPT-6).

[Paper](note.pdf) · [Lean proof and replay commands](lean/README.md)

## The Porod–Rosenthal prize problem of 1994

The sum ranges over all strictly increasing $N$-tuples of integers, including negative labels. Take $N\ge2$ and an integer $0\le 2a\le N-1$.

> As a function of $N$ and $a$, how large does $k$ need to be so that the sum
>
> $$
> \sum_{\lambda_1<\cdots<\lambda_N}
> \left(\sum_{\substack{1\le j\le N\\\lambda_j\le a}}
> \frac{(-1)^j\binom{-\lambda_j-a+N-2}{N-2-2a}}
> {\prod_{r=j+1}^N(\lambda_r-\lambda_j)\prod_{r=1}^{j-1}(\lambda_j-\lambda_r)}\right)^{2k}
> \left(\prod_{1\le r<s\le N}(\lambda_s-\lambda_r)\right)^2
> $$
>
> is finite?
>
> [Ursula Porod and Jeffrey Rosenthal, 24 March 1994, prize sheet, p. 1](https://probability.ca/jeff/ftpdir/open.pdf#page=1)

**Answer.** For $2a\le N-2$ and positive integer $k$, convergence is equivalent to

$$
k>\max\left\{\frac{N^2}{2(2a+1)},\,N-\frac12\right\}.
$$

Both inequalities are strict. The first finite integer time is $\max\{N,1+\lfloor N^2/(4a+2)\rfloor\}$. For real $k>0$ the same strict criterion holds after taking the absolute value inside the power.

When $2a=N-1$ the bottom binomial index is $-1$. In the coefficient-extraction convention, $\binom{-1}{-1}=1$ and $\binom{m}{-1}=0$ for $m\ge0$. This selects just $\lambda_j=a$ and gives the same criterion. If all negative lower indices give zero, every term vanishes for $k>0$. For $N=1$, $a=0$, extraction leaves only one term.

## A uniform coefficient estimate

Put $p=2a+1$, $d=N-p$, $z_j=\lambda_j-a$ and $S=\{z_1,\ldots,z_N\}$. For any finite set of distinct integers write

$$
D_S f=\sum_{z\in S}\frac{f(z)}{\prod_{y\in S\setminus\{z\}}(z-y)},\qquad
K_0(z)=\mathbf1_{\{z=0\}},\qquad
K_{m+1}(z)=\mathbf1_{\{z\le0\}}\binom{m-z}{m}.
$$

The inner sum is $(-1)^N D_S K_d$. At $z_j$ the signed denominator has $N-j$ negative factors. For $d=m+1$, the lower index is precisely $m=N-2-2a$. Translation preserves the Vandermonde $V=\prod_{i<j}(z_j-z_i)$.

Let $R_z=|2z-1|$. **For any prescribed $T\subseteq S$ of size $|S|-d$** we have

$$
|D_S K_d|\prod_{z\in T}R_z\le 4^{|S|}2^d.
$$

Here is the benefit of prescribing the product. Deleting a node outside $T$ leaves all its factors available. For $S_j=S\setminus\{j\}$, canceling one denominator factor gives

$$
(i-j)D_S f=D_{S_j}f-D_{S_i}f,\qquad
D_S((c-z)f(z))=(c-j)D_S f-D_{S_j}f.
$$

These formulas also show that $D_S$ annihilates polynomials of degree below $|S|-1$.

* For $d=0$, only the zero node can contribute, and every other radius is at most $3|z|$.
* For $d=1$ we get the stronger bound $4^{|T|}$ by induction. A singleton is immediate. On larger sets, if the step function is constant the difference is zero. Otherwise take the omitted node $j$ and an $i\in T$ on the opposite side of $1/2$. Then $R_i\le2|i-j|$. In the first identity use $T\setminus\{i\}$ in **both** smaller differences. The cost is at most four.
* To pass from $d\ge1$ to $d+1$, take any $j\in S\setminus T$. Since $dK_{d+1}(z)=(d-z)K_d(z)$, use the second identity with $c=d$. For the first term use $T\cup\{j\}$ and $|d-j|\le d R_j$. For the other term use $T$ on $S_j$. After dividing by $d$ we have at most twice the previous bound.

## Two inequalities control the full sum

For a coefficient $D$ we only need $|D|\prod_{z\in T}R_z\le C_\eta M^\eta$ for the $p$ largest radii, $M=\prod_{z\in S}R_z$, and arbitrarily small $\eta>0$. The prize estimate even permits $\eta=0$.

Let $c$ be the smallest log-radius in $T$. Put $e_z=\max(0,\log R_z-c)$ and $E=\sum_z e_z$. Then $\sum_{z\in T}\log R_z=pc+E$ and $\log M\le Nc+E$. Every pair has distance at most the larger radius. Thus its contribution to $\log V$ is at most $c+e_z+e_y$. For $q>1$,

$$
\log(V^2M^q)\le [N(N-1)+qN]c+[2(N-1)+q]E.
$$

With $u=2k$, the strict conditions $up>N^2$ and $u>2N-1$ let us choose $q$ just above one so that this is at most $u(pc+E)$. Choose $\eta$ with $q-u\eta>1$. Now

$$
|D|^u V^2\le C_\eta^u\prod_{z\in S}R_z^{-(q-u\eta)}.
$$

The right side sums even over unrestricted integer tuples by the ordinary $p$-series test. No assumption on nearby spacings is needed.

## Why equality diverges

A summable nonnegative family has arbitrarily small total mass outside a sufficiently large finite set. Both blocks below eventually escape every such set.

1. **All nodes large.** For $d=m+1\ge1$ and integer $R\ge1$, choose one integer per interval $[(3i-2)R,(3i-1)R)$, $0\le i<N$. There are $R^N$ tuples, every gap is at least $R$, and just the negative node contributes. Its numerator is at least $R^m/m!$ and the denominator is $O(R^{N-1})$. Thus $|D|\gtrsim R^{-p}$ and the block mass is at least a constant times $R^{N^2-up}$.
2. **One node large.** Fix $0,1,\ldots,N-2$ and take the last node in $[N-1+R,N-1+2R)$. Only zero contributes, with numerator one, even for $d=0$. Now $|D|\gtrsim R^{-1}$, $V\gtrsim R^{N-1}$ and the $R$ choices give mass at least a constant times $R^{2N-1-u}$.

Neither exponent can be nonnegative. For $d=0$, $p=N$ and the second condition implies the first. This proves the prize theorem.

## Companion walk on the unitary group

In [Porod and Rosenthal’s companion notes, pp. 1–2](https://probability.ca/jeff/ftpdir/L2.pdf#page=1), one step has law $\mu_b$ given by an independent Haar conjugate of $\operatorname{diag}(e^{i\theta},1,\ldots,1)$ with angle density proportional to $\sin^b(\theta/2)$ on $[0,2\pi]$. For integers $0\le b<N$ and $k\ge1$ we obtain

$$
\mu_b^{*k}\text{ has an }L^2\text{ density}
\quad\Longleftrightarrow\quad k>\max\left\{\frac{N^2}{2(b+1)},N-\frac12\right\}.
$$

For $N=1$ the law is Haar. Otherwise put $p=b+1$, $d=N-p$, $z_j=\lambda_j-\lceil b/2\rceil$, $\epsilon=\lceil b/2\rceil-b/2$ and $c_j=\prod_{\ell\ne j}(z_j-z_\ell)^{-1}$. The Weyl dimension and character formulas at coincident eigenvalues give

$$
d_\lambda=\frac{V}{\prod_{j=1}^{N-1}j!},\qquad
\frac{\chi_\lambda(w,1,\ldots,1)}{d_\lambda}
=\frac{(N-1)!}{(w-1)^{N-1}}\sum_j c_j w^{\lambda_j}.
$$

Centrality gives scalar transforms $r_\lambda$ equal to the mean normalized character. By Peter–Weyl and Plancherel the condition is $\sum_\lambda V^2 |r_\lambda|^{2k}<\infty$. Conversely the square-summable transforms give an $L^2$ function, and density of matrix coefficients identifies its measure with the convolution.

Since $D_S$ kills polynomials of degree less than $N-1$, the first $N-1$ Taylor coefficients of $\sum_j c_j w^{z_j}$ at $w=1$ vanish. There is a finite Laurent identity

$$
\sum_j c_j w^{z_j}=(w-1)^d\sum_\ell h_\ell w^\ell.
$$

Use $w=e^{i\theta}$ and $\sin(\theta/2)=e^{-i\theta/2}(w-1)/(2i)$. Up to a fixed nonzero constant, $r_\lambda$ is the integral over $[0,2\pi]$ of $\sum_\ell h_\ell e^{i(\ell+\epsilon)\theta}$. For $\epsilon=0$ it selects $h_0$. For $\epsilon=1/2$ it gives $2i\sum_\ell h_\ell/(\ell+1/2)$. Pairing Laurent coefficients with any function $f$ on the integers gives

$$
D_S f=\sum_\ell h_\ell\Delta^d f(\ell),\qquad \Delta f(z)=f(z+1)-f(z).
$$

Pascal’s rule gives $\Delta^d K_d=(-1)^d K_0$, also for $d=0$. This proves the even case $b=2a$ and explains the extraction convention.

## Odd powers by simple fractions

For $A_r=r+1/2$ define

$$
H(z)=\sum_{r\ge0}\left(\frac1{A_r}-\frac1{A_r+|z|}\right)
=\sum_{0\le r<|z|}\frac1{A_r},\qquad P_m(z)=\prod_{h=0}^{m-1}(A_h-z).
$$

The telescoping formula gives $\Delta H(z)=1/(z+1/2)$ on both sides of zero. Take $F_0(z)=1/(z+1/2)$ and $F_{m+1}=P_m H$. From $P_{m+1}(z+1)=-(z+1/2)P_m(z)$ one obtains

$$
\Delta(P_{m+1}(H+C))=-(m+1)P_m(H+C+1/(m+1)).
$$

Hence $\Delta^{m+1}F_{m+1}=(-1)^m m! F_0$. Thus it suffices to bound $D=D_S F_d$.

**Upper bound.** For $d=0$, the simple pole has absolute divided difference $\prod_z |z+1/2|^{-1}$ and $R_z\le6|z+1/2|$. For $d=1$ let $j$ be the omitted node. For any $0<\eta\le1$ the bound is

$$
|D_S H|\prod_{z\in S_j}R_z\le4^{|S|-1}M^\eta\sum_{r\ge0}A_r^{-1-\eta}.
$$

For a singleton the $r$th summand is at most $A_r^{-1}\min(1,|z|/A_r)\le R_z^\eta A_r^{-1-\eta}$. If the nodes straddle $1/2$, use the same deletion argument as for the step function. Otherwise, for at least two nodes, $|z|$ is linear on the nodes. The constant disappears and the remaining simple pole has absolute divided difference $\prod_z B_z^{-1}$ with $B_z=A_r+|z|$. Use $B_j\ge A_r$ and $R_z/B_z\le2$ elsewhere. At one other node use the stronger inequality $R_z/B_z\le\min(2,R_z/A_r)\le 2 M^\eta A_r^{-\eta}$. Sum over $r$. The affine recursion with $|A_m-j|\le(m+2)R_j$ handles the polynomial factors as in the even case. The preceding product comparison now applies.

**Lower bound.** For $d=m+1$ on nonnegative nodes every pole contributes with the same sign.

$$
(-1)^N D_S F_{m+1}=\sum_{r\ge0}
\frac{\prod_{h=0}^{m-1}(A_h+A_r)}{\prod_{z\in S}(A_r+z)}.
$$

Indeed $D_S$ kills $P_m$ and the polynomial quotient of $P_m(z)/(z+A_r)$. The remainder is $P_m(-A_r)$ times the simple pole. The exchange of sums is legitimate by absolute convergence at each of the finitely many nodes.

Shift the first block by $2R+1$ so every node is positive. Keep the $R$ terms $R\le r<2R$, each at least a constant times $R^{m-N}$. This gives $|D|\gtrsim R^{-p}$. On the second block the term $r=0$ alone gives $|D|\gtrsim R^{-1}$. For $d=0$ the product formula gives the second bound directly. These are exactly the lower estimates required.

## Related Work

The 1994 [prize sheet](https://probability.ca/jeff/ftpdir/open.pdf) and [companion notes, p. 2](https://probability.ca/jeff/ftpdir/L2.pdf#page=2) print a lower bound with $a+1$. For the printed binomial, on their ray $(-L,L,2L,\ldots,(N-1)L)$ the summand has order $L^{N(N-1)-2k(2a+1)}$ in the ordinary range. The factor $a+1$ would correspond to $a$ denoting the angular exponent. For instance $N=10$, $a=1$, $k=17$ gives convergence of the printed series.

[Porod (1995), Theorem 3.1 and §4, Example 2(a)](https://doi.org/10.1007/BF01375829) gives lower bounds for subgroup averages, including a uniform angle. [Porod (1996), Remark 1.2 and §3](https://doi.org/10.1007/BF01247837) discusses the uniform and $b=N-1$ laws and supplies the character formulas. The cutoff problem concerns the size of the distance to equilibrium. The present question concerns finiteness at fixed $N$. For the classical divided-difference product rule see [de Boor (2005), Corollary 28](https://arxiv.org/pdf/math/0502036v1#page=10). Here the choice of a deleted node outside a prescribed product lets the same argument handle arbitrary spacings.

Searches through 27 December 2026 included 2025–26 material on arXiv, Hexagon and public repositories for random unitary reflections, convolution powers, character ratios and the prize sum. We found no other proof of this precise criterion. This does not establish priority.

## Verification

[The Lean project](lean/README.md) proves the prize series criterion and both endpoint conventions. It also proves both finite-difference identities and the numerical series criterion for every integer angular exponent. The Weyl specialization, angular integration, Laurent pairing and Peter–Weyl identification with the group remain paper arguments. The revision replaces the former contour and dyadic proof with elementary recurrences and products of convergent series. It also replaces the odd-power asymptotic argument by a positive pole expansion.

## AI Usage

OpenAI Dot developed the original Fourier argument. OpenAI Codex (GPT-6) developed the elementary estimates, revised the proof and formalized the series.

## AI Reviewers

A separate OpenAI Dot review covered the original contour argument and the source conventions. That review predates this revision.
