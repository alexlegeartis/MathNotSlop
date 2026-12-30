# Approximating the density of a set of multiples by a truncated gcd matrix

**Alexey Kravatskiy · 15 December 2026 · [Math Not Slop](https://mathnotslop.github.io/)**

## Abstract

For a finite set $F\subseteq[1,N]\cap\mathbb{N}$, we approximate the density of the integers divisible by a member of $F$ using the gcd matrix on least common multiples of subfamilies of $F$ up to $N^u$. We prove that the worst additive error has logarithm $-u(\log u+\log\log u-1+o(1))$ as $u\to\infty$, uniformly over $N$ and $F$. The primes in $(\sqrt N,N]$ give a matching lower bound. We give a finite estimate with explicit constants and deduce a criterion for Behrend sequences in which each permitted least common multiple is bounded in terms of its own generators. The underlying union bound is classical (Gallot–Kounias), and the Behrend-sequence criterion is an alternative to the earlier criterion of Howe, Huffman, Kohlmeyer and Kruer (November 2026).

## 1. Statement

Write $M_A=\bigcup_{a\in A}a\mathbb{N}$ and, for finite $F$, let $\delta(F)$ be the natural density of $M_F$. The latter exists by periodicity. For $N\ge2$, $F\subseteq\{1,\ldots,N\}$ and $u\ge1$ put
$$
 \mathcal{L}_u(F;N)=\{\operatorname{lcm} S:\ \varnothing\ne S\subseteq F,\ \operatorname{lcm} S\le N^u\}.
$$
For a finite set $D$ of positive integers define
$$
 G_D=(\gcd(d,e))_{d,e\in D},\qquad
 R(D)=\mathbf{1}^{\mathsf T}G_D^{-1}\mathbf{1},\qquad R(\varnothing)=0 .
$$
Here $\mathbf{1}$ is the all-ones column of the indicated size. Invertibility follows from Lemma 2.

**Theorem 1.** For all finite $F$ as above, including sets containing prime powers,
$$
 0\le R(\mathcal{L}_u(F;N))\le\delta(F).
$$
Define $\Delta(u)=\sup_{N,F}\{\delta(F)-R(\mathcal{L}_u(F;N))\}$. Then
$$
\log\Delta(u)=-u(\log u+\log\log u-1+o(1))\qquad (u\to\infty).\tag{1}
$$
One explicit estimate, with no asymptotic qualification, is $\Delta(256)<10^{-6}$.

There is a distinction between removing the cutoff and controlling the error it incurs. With all least common multiples admitted, inclusion–exclusion gives the full indicator exactly. Our assertion concerns a finite matrix of order at most $N^u$, independently of the size of $\operatorname{lcm} F$. For fixed additive tolerance one may even take the order polynomial in $|F|$: discard generators larger than $2|F|/\varepsilon$, losing at most $\varepsilon/2$ by the union bound, and take $u$ such that $\Delta(u)\le\varepsilon/2$. The retained least common multiples can be listed by adjoining one generator at a time, retaining distinct values below the cutoff. No discarded value can re-enter at a later step. This gives a polynomial-size test, not a claim of practical running time at the displayed constant.

Erdős asked for conditions on $A$ characterizing $d(M_A)=1$ [2, p. 77]. Davenport and Erdős [1] give a criterion using the densities of finite prefixes; see also Hall and Tenenbaum [3] and Tenenbaum [5]. Howe, Huffman, Kohlmeyer and Kruer [4, Theorem 1.1] had already answered the general question in November 2026, using intersection with nested divisor-closed families. Section 5 gives an alternative answer to Erdős's question by deducing a signed gcd-energy criterion from the finite estimate. It imposes a size restriction relative to the largest generator actually used, so appending unrelated larger generators cannot enlarge the allowed cutoff for a fixed subfamily.



## 2. Projection and interpolation

Put $L_p=\lfloor\log N/\log p\rfloor$ for $p\le N$. On the finite product of the chains $\{0,\ldots,L_p\}$ take independent coordinates $\mathbf{Z}_p$ with
$$
 \mathbb{P}(\mathbf{Z}_p\ge k)=p^{-k}\quad(0\le k\le L_p).
$$
Thus $Z=\prod_{p\le N}p^{\mathbf{Z}_p}$ describes the prime valuations of an integer truncated at the indicated levels: this follows by taking the integer uniformly modulo $\prod_{p\le N}p^{L_p}$ and applying the Chinese remainder theorem. Put $f(z)=\mathbf{1}_{\exists a\in F:\ a\mid z}$ for any $z$ in this divisor lattice. We have $\mathbb{E} f(Z)=\delta(F)$.

The quantity $R(D)$ is the Gallot–Kounias lower bound on the probability of a union [6, 7]. In fact, for the events $E_d=\{d\mid Z\}$, write $p_d=\mathbb P(E_d)=1/d$ and $Q_{de}=\mathbb P(E_d\cap E_e)=1/\operatorname{lcm}(d,e)$. Kounias's formula is $p^{\mathsf T}Q^{-1}p$ [6, Theorem 1.1, Eq. (5)]; diagonal rescaling makes this exactly $R(D)$. Lemma 2 records the corresponding projection error in the valuation model, for use in analyzing the effect of the cutoff.

**Lemma 2.** For any subset $D$ of the nonempty-subfamily least common multiples, the squared distance in $L^2$ from $f$ to the span of $\{d\mathbf{1}_{d\mid Z}:d\in D\}$ is $\delta(F)-R(D)$.

*Proof.* The full set of divisor indicators forms a basis: ordering the divisors by size makes the evaluation matrix triangular with diagonal one. Every point has positive probability, so any subfamily is linearly independent. The Gram entries of the indicated rescaled vectors are $de/\operatorname{lcm}(d,e)=\gcd(d,e)$, and their inner products with $f$ are all one, since $d\mid Z$ implies $f(Z)=1$. Orthogonal projection gives the result, as $\|f\|_2^2=\delta(F)$.

$\square$

Every function $h$ of the valuations has a unique expansion $h(z)=\sum_{d\mid z}c_d(h)$. Its coefficients are the finite differences
$$
c_d(h)=\sum_{e\mid d}\mu(d/e)h(e),\qquad
 |c_d(h)|\le 2^{\omega(d)}\|h\|_\infty,\tag{2}
$$
where $\mu$ is the Möbius function and $\omega$ counts distinct prime factors. In particular, inclusion–exclusion and uniqueness give
$$
c_d(f)=\sum_{\substack{\varnothing\ne S\subseteq F\\\operatorname{lcm} S=d}}(-1)^{|S|+1}.\tag{3}
$$
Thus truncating this expansion never introduces a divisor that is not a least common multiple of a nonempty subfamily.

For a block of primes $B$, write $z_B=\prod_{p\in B}p^{v_p(z)}$, and $\Omega(z_B)=\sum_{p\in B}v_p(z)$. We may expand only in the variables of $B$, leaving the other coordinates fixed. Operators retaining specified indices in disjoint blocks commute: the full finite differences factor over coordinates. Their product retains exactly the simultaneous restrictions on the prime parts of $d$.

**Lemma 3.** In disjoint blocks $B_j$, truncate the expansion to $\Omega(d_{B_j})\le b_j$ and call the resulting operator $Q$. Set $K_j=\Omega(Z_{B_j})$,
$$
 W=\prod_{j:K_j>b_j}3^{K_j},\qquad
 \eta=\sum_j\mathbb{E}[9^{K_j}\mathbf{1}_{K_j>b_j}].
$$
Suppose $|h(z)|\le H(z')$, where $z'$ collects the coordinates outside these blocks. Then
$$
 |Qh(Z)|\le WH(Z'),\qquad
 \mathbb{E} W^2\le e^\eta,\qquad
 \|(I-Q)h\|_2^2\le 4(e^\eta-1)\mathbb{E} H(Z')^2 .
$$

*Proof.* At a given evaluation point, every block with $K_j\le b_j$ sums its complete expansion and so can be evaluated first, with no increase in size. For a remaining block, the sum of the bounds in (2) over divisors of $z_{B_j}$ costs at most $\prod_{p\in B_j}(1+2v_p(z))\le3^{K_j}$. Independence gives the second assertion. If no block exceeds its cutoff, the error vanishes. Otherwise $W\ge3$, so $(1+W)^2\le 4(W^2-1)$. The third assertion follows by independence from the remaining coordinates.

$\square$

We shall use the elementary bound
$$
\sum_{y<p\le y^2}\frac1p\le4\quad(y>1),
 \qquad
 \sum_{\substack{y<p\le y^2\\p>100}}\frac1p\le3 .\tag{4}
$$
Indeed, for $n=\lfloor y^2\rfloor$, the inequalities
$\log(n!)\ge\sum_{p\le n}\lfloor n/p\rfloor\log p\ge(n/2)\sum_{p\le n}(\log p)/p$
give the first bound. For the second, there is nothing to prove if $y\le10$. Otherwise use $\lfloor n/p\rfloor\ge n/p-1$ and $\theta(n)=\sum_{p\le n}\log p\le 2n$ to get $2+2/\log y<3$. The bound on $\theta$ follows by induction from $\theta(n)-\theta(\lceil n/2\rceil)\le n\log2$, by the central binomial coefficient, with $n\le3$ checked directly.

For $1<s<p$ the geometric law gives
$$
\mathbb{E} s^{\mathbf{Z}_p}\le\frac{1-1/p}{1-s/p}
 =1+\frac{s-1}{p-s}.\tag{5}
$$

**Proposition 4.** For every $N,F$ the squared error in Theorem 1 at $u=256$ is less than $10^{-6}$.

*Proof.* Keep all powers of $p\le100$ and apply Lemma 3 to
$$
 B_j=\{p>100:N^{2^{-j-1}}<p\le N^{2^{-j}}\},\qquad b_j=114+j,\quad j\ge0.
$$
Only finitely many blocks are nonempty. Since there are 25 primes at most 100, every retained divisor satisfies
$\log_N d\le25+\sum_{j\ge0}2^{-j}(114+j)=255$.
By (4) and (5),
$$
 \mathbb{E} 27^{K_j}\le\exp\left(\frac{26}{1-27/100}\cdot3\right)\le e^{108},
 \qquad
 \eta\le \tfrac32 e^{108}3^{-114}<5\cdot10^{-8}.
$$
The result follows from $4(e^\eta-1)<10^{-6}$, (3) and Lemma 2.

$\square$

## 3. Upper bound with the sharp linear term

Assume $u$ is sufficiently large. If $N\le u$, then $\operatorname{lcm} F\le N^{|F|}\le N^u$, and (3) is exact. Henceforth $N>u$. All estimates below are uniform in $N$ and $F$.

### 3.1. Small primes

Keep all powers of primes $p\le\sqrt u$. For $\sqrt u<p\le N^{1/u}$ use Lemma 3 with
$$
 B_j=\{p>\sqrt u:N^{2^{-j-1}/u}<p\le N^{2^{-j}/u}\},
 \qquad b_j=\lceil8u\rceil+j .
$$
Call the operator $Q$. The combined contribution to $\log_N d$ from the unrestricted small primes and the retained blocks is at most
$$
 \sqrt u+\frac1u\sum_{j\ge0}2^{-j}(\lceil8u\rceil+j)\le\sqrt u+20 .
$$
Taking $r=u^{1/3}$ gives $9r/p\le1/2$ throughout these blocks for all sufficiently large $u$. Equations (4) and (5) yield
$$
 \mathbb{E}(9r)^{K_j}\le e^{72r},\qquad
 \eta\le e^{72r}\frac{r^{-\lceil8u\rceil}}{1-r^{-1}}\le e^{-2u\log u}.
$$
The blocks may all be empty. In particular, the cost of these coordinates in the exponent is $o(u/\log u)$.

### 3.2. The remaining coordinates

Put $w_p=\log_N p$, and split the remaining primes into
$$
 \mathcal{P}=\{p:\max(\sqrt u,N^{1/u})<p\le\sqrt N\},
 \qquad \mathcal{T}=\{p:\sqrt N<p\le N\}.
$$
For these coordinates together use a single truncation $T$ to indices $d'$ supported on $\mathcal{P}\cup\mathcal{T}$ satisfying $\log_N d'\le v$, where $v=u-\sqrt u-20$. Fix the small coordinates arbitrarily. Every generator $a\le N$ contains at most one prime of $\mathcal{T}$, to the first power. Thus for fixed $\mathcal{P}$-coordinates the function of the $\mathcal{T}$-coordinates is identically zero, identically one, or the logical OR of some of the tests $p\mid z$ for $p\in\mathcal{T}$. Each of its coefficients has absolute value at most one. Applying (2) in $\mathcal{P}$ then bounds the coefficient at $d'$ by $2^{\omega(d'_{\mathcal{P}})}$.

Set $\lambda=\log u+\log\log u$. In the omitted terms insert $1\le\exp(\lambda(\log_N d'-v)/2)$ and sum the absolute values over divisors. The resulting bound is independent of the fixed small coordinates:
$$
|(I-T)f(Z)|\le H :=
 e^{-\lambda v/2}
 \prod_{p\in\mathcal{P}}\left(1+2\sum_{k=1}^{\mathbf{Z}_p}e^{\lambda k w_p/2}\right)
 \prod_{p\in\mathcal{T}}(1+\mathbf{Z}_p e^{\lambda w_p/2}).\tag{6}
$$
By independence and $\mathbb{P}(\mathbf{Z}_p=k)\le p^{-k}$,
$$
\log\mathbb{E} H^2
 \le -\lambda v
   +\sum_{p\in\mathcal{P}}\log\left(1+9\sum_{k=1}^{L_p} k^2p^{-k}e^{\lambda k w_p}\right)
   +\sum_{p\in\mathcal{T}}\frac{e^{\lambda w_p}+2e^{\lambda w_p/2}}p .\tag{7}
$$
The coefficient of $e^{\lambda w_p}/p$ in the last sum is one. Applying the general finite-difference bound also to these primes would lose the linear term of (1).

**Lemma 5.** In (7) the middle sum is $o(u)$, and the last sum is at most $(1+o(1))u$.

*Proof.* Let $\alpha=\lambda/\log N$. If $\alpha\ge3/4$, then $N\le(u\log u)^{4/3}$. There are at most $(u\log u)^{2/3}$ terms in the middle sum, each $O(\log u)$ since $L_p=O(\log u)$ and $e^{\lambda k w_p}\le e^\lambda$ for $k\le L_p$. If $\alpha<3/4$ then $q=p^{\alpha-1}\le2^{-1/4}$, and $\sum_{k\ge1} k^2 q^k=O(q)$. Now
$$
 \sum_{p\in\mathcal{P}}q\le e^{\lambda/2}\sum_{N^{1/u}<p\le\sqrt N}p^{-1}
 \ll e^{\lambda/2}\log u=o(u);
$$
the reciprocal sum is bounded using $O(\log u)$ applications of (4).

For $\mathcal{T}$, the terms with $2e^{\lambda w_p/2}$ contribute $O(e^{\lambda/2})=o(u)$ by (4). We estimate the remaining sum $\sum_{\sqrt N<p\le N}p^{\alpha-1}$. If $\alpha\ge1$, it is at most $N^{\alpha-1}\pi(N)\le(1+o(1))e^\lambda/\log N\le(1+o(1))u$, by the prime number theorem and $N>u$. If $\alpha<1$, partial summation, omitting the nonpositive lower endpoint, gives the upper bound
$$
 (1+o(1))\left\{\frac{e^\lambda}{\log N}+
 (1-\alpha)\int_{\sqrt N}^{N}\frac{x^{\alpha-1}}{\log x}\,\mathrm{d} x\right\}.
$$
The prime number theorem is uniform here since $x\ge\sqrt N>\sqrt u$. With $s=\log_N x$, the integral is $\int_{1/2}^1e^{\lambda s}\,\mathrm{d} s/s=(1+o(1))e^\lambda/\lambda$, by one integration by parts. The first term in braces is $\alpha e^\lambda/\lambda$, so the total is at most $(1+o(1))e^\lambda/\lambda=(1+o(1))u$.

$\square$

### 3.3. Combining the truncations

The trial function $QTf$ retains only nonempty-subfamily least common multiples up to $N^u$, by the degree budgets and (3). The identity $f-QTf=(I-Q)f+Q(I-T)f$, Lemma 3, and (6) give
$$
 \|f-QTf\|_2\le 2\sqrt{e^\eta-1}+e^{\eta/2}\sqrt{\mathbb{E} H^2}.
$$
By Lemma 5 and $\lambda(\sqrt u+20)=o(u)$, its square is at most $\exp(-\lambda u+u+o(u))$. This proves the upper bound by Lemma 2. In particular the proof constructs a truncation of the actual coefficients in (3) with this error, a fact useful below.

## 4. Matching lower bound

Take $F$ to consist of all primes $\sqrt N<p\le N$, and let $X_p=\mathbf{Z}_p$, $w_p=\log_N p$ for $p\in F$. Write
$$
 \Pi=\prod_{p\in F}(1-1/p),\qquad S_N=\sum_{p\in F} w_p X_p .
$$
The random variables $\psi_p=(X_p-1/p)/\sqrt{p^{-1}(1-1/p)}$ give an orthonormal product basis $\psi_B=\prod_{p\in B}\psi_p$ for functions of these Bernoulli coordinates. Since $f=1-\prod_{p\in F}(1-X_p)$, for $\varnothing\ne B\subseteq F$ we have
$$
 |\langle f,\psi_B\rangle|^2=\Pi^2\prod_{p\in B}(p-1)^{-1}
   =\Pi\mathbb{P}(\{p\in F:X_p=1\}=B).
$$
If $\sum_{p\in B}w_p>u$, every retained monomial omits a variable in $B$ and is orthogonal to $\psi_B$. Consequently
$$
\delta(F)-R(\mathcal{L}_u(F;N))\ge\Pi\mathbb{P}(S_N>u).\tag{8}
$$

For fixed $t$, as $N\to\infty$, $\Pi\to1/2$ and
$$
 K_N(t)=\log\mathbb{E} e^{tS_N}
 =\sum_{p\in F}\log(1+(e^{tw_p}-1)/p)
 \longrightarrow K(t)=\int_{1/2}^1\frac{e^{ts}-1}{s}\,\mathrm{d} s .
$$
The first two derivatives converge as well: the errors from replacing the logarithms by their linear terms, including either derivative, are $O_t(\sum_{p>\sqrt N}p^{-2})$, and the remaining sums converge by Mertens' prime reciprocal formula, first for step functions of $w_p$, then by uniform approximation for continuous functions.

Choose $t=t(u)>0$ so that
$$
 K'(t)=(e^t-e^{t/2})/t=u+u^{2/3}.
$$
For large $u$ this has a unique solution. Taking logarithms gives $t-\log t=\log u+o(1)$, hence $t=\log u+\log\log u+o(1)$. Also $K(t)\sim e^t/t\sim u$ and $K''(t)\le K'(t)$. For each $u$ choose $N$ sufficiently large that $\Pi\ge1/3$ and the three errors for $K_N,K_N',K_N''$ at this $t$ are at most one. Under the tilted probability with density $e^{tS_N-K_N(t)}$, the mean of $S_N$ is $u+u^{2/3}+O(1)$ and the variance is $O(u)$. Chebyshev's inequality therefore gives tilted probability $1-O(u^{-1/3})$ to $u<S_N<u+2u^{2/3}$. Changing measure back,
$$
 \mathbb{P}(S_N>u)\ge (1-O(u^{-1/3}))\exp\{K_N(t)-t(u+2u^{2/3})\}.
$$
Together with (8) this gives the matching lower bound in (1) and completes the proof of Theorem 1.

## 5. A criterion using the generators themselves

All logarithms without subscripts are natural. For $m>e^e$, set
$$
 B_c(m)=m^{\,c\log\log m/\log\log\log m}.
$$
For $c>1$, $y>e^e$, define $\mathcal{D}_c(A;y)$ as the set of all $d=\operatorname{lcm} S$ with $\varnothing\ne S\subset A$ finite, all prime factors of all members of $S$ exceeding $y$, $m=\max S>y$, and $d\le B_c(m)$.

**Corollary 6.** Fix $c>1$. For any $A\subseteq\mathbb{N}$, $d(M_A)=1$ if and only if either $1\in A$, or for every sufficiently large $y$ there are finitely supported real weights $(w_d)_{d\in\mathcal{D}_c(A;y)}$ satisfying
$$
\sum_d w_d=1,\qquad \sum_{d,e}w_dw_e\gcd(d,e)\le2.\tag{9}
$$
The weights may have either sign. The number $2$ can be replaced by any fixed real constant strictly larger than one.

We first show that the degree restriction can be imposed separately at successive scales without a large cumulative error. This does not follow just by taking a larger global $N$ for the same generators.

**Lemma 7.** Fix $1<a<c$, and $1<b<c/a$. Put $N_j=\lfloor\exp(b^j)\rfloor$ and $u_j=a\log j/\log\log j$ for large $j$. Let $F$ be any finite set of integers exceeding $N_{J-1}$, write $f_j$ for the multiples indicator of $F\cap[1,N_j]$, and take $K\ge J$ with $F\subseteq[1,N_K]$. In the product valuation model up to $N_K$ there is a linear combination $P$ of divisor indicators $\mathbf{1}_{d\mid Z}$ with
$$
 d=\operatorname{lcm} S,\quad\varnothing\ne S\subseteq F,\quad d\le B_c(\max S),
 \qquad \|f_K-P\|_2=o_{J\to\infty}(1),
$$
uniformly in $K,F$.

*Proof.* Set $h_j=f_j-f_{j-1}$ and use the operators $Q_j,T_j$ from Section 3 at $(N_j,u_j)$, projecting the prime valuations to the corresponding shorter chains when needed. Put
$$
 P=\sum_{j=J}^K Q_jT_j h_j .
$$
The coefficient of any $d$ in $h_j$ is the difference of the two sums (3). Every surviving contribution contains a generator $m'>N_{j-1}$. For $m=\max S\in(N_{j-1},N_j]$,
$$
 \frac{u_j\log N_j}{\log m}\le (ab+o(1))\frac{\log j}{\log\log j},
 \qquad
 \frac{\log\log m}{\log\log\log m}=(1+o(1))\frac{\log j}{\log\log j}
$$
uniformly in the indicated range. Thus $d\le N_j^{u_j}\le B_c(m)$ for large $J$.

For the error write
$$
 h_j-Q_jT_j h_j=g_j+r_j,\qquad
 g_j=(I-T_j)h_j,\qquad r_j=(I-Q_j)T_jh_j .
$$
Both $f_j$ and $f_{j-1}$ are indicators from generators at most $N_j$, so (6) applies to each. Denote its right hand side at this scale by $H_j$, and let $J_j$ be the same right hand side with $\lambda/2$ replaced throughout by $\lambda$. Then $|g_j|\le 2H_j$ and $|g_j|\le 2J_j$. Both bounds depend only on primes in $(N_j^{1/u_j},N_j]$. We claim that
$$
\mathbb{E} H_j^2\le j^{-a+o(1)},\qquad
 \mathbb{E} J_j\le j^{-a+o(1)}.\tag{10}
$$
The first estimate is (7). For the second, compare the one-prime factors in $J_j$ with the squares of those in $H_j$: each term of the former is bounded by a diagonal term of the latter. Their prefactors agree after squaring, so $J_j\le H_j^2$. This proves (10). Since $|T_j h_j|\le 1+2H_j$, Lemma 3 gives
$$
 \|r_j\|_2\le2(e^{\eta_j}-1)^{1/2}(1+2\|H_j\|_2)\le j^{-a+o(1)}
$$
by the small-prime estimate $\eta_j\le\exp(-2u_j\log u_j)$. The sum of these norms tends to zero with $J$.

For $J\le j<k\le K$ such that $N_j<N_k^{1/u_k}$, the variables $J_j,J_k$ depend on disjoint coordinates. The sum of $|\mathbb{E} g_jg_k|$ over these pairs is at most $4(\sum_{j\ge J}\mathbb{E} J_j)^2=o(1)$. Otherwise $k-j\le\log_b(2u_k)$ for large $J$. For each $k$ there are only $O(1+\log u_k)$ such indices, including the diagonal, and Cauchy–Schwarz bounds each expectation in absolute value by $k^{-a+o(1)}$ using (10). These tails also tend to zero because $a>1$. Consequently $\|\sum_{j=J}^K g_j\|_2=o(1)$ uniformly. The claimed error follows by telescoping.

$\square$

*Proof of Corollary 6.* Suppose first that $1\notin A$ and the weights exist. For any finite support $D$ of such weights let $V=\sum_{d\in D}w_d d\mathbf{1}_{d\mid Z}$ in a sufficiently large product model. Its mean is one, its second moment is at most two, and it vanishes outside $M_D$. Thus $\delta(D)\ge1/2$ by Cauchy–Schwarz. Also $M_D\subseteq M_A$. Repeating with $y$ larger than every prime already used produces arbitrarily many events on pairwise disjoint prime sets. These are independent by the Chinese remainder theorem. Therefore the lower density of $M_A$ is at least $1-2^{-k}$ for every $k$.

Conversely, suppose $d(M_A)=1$, with $1\notin A$. For fixed $Y$, let $A_Y$ be the elements of $A$ with all prime factors exceeding $Y$. The set $M_{A_Y}$ still has density one, a standard fact about Behrend sequences (see also Bettin [10, proof of Proposition A.5]). Indeed, among the positive integers coprime to $\prod_{p\le Y}p$ only such generators can contribute. More precisely, take finite prefixes of $A$ whose multiples have density arbitrarily close to one, using Davenport–Erdős [1]. Conditional on avoiding those finitely many primes, an event of fixed positive probability, the omitted mass tends to zero. This conditional density for the retained generators equals their unconditional density by the Chinese remainder theorem.

Fix $y$ and take $Y=N_{J-1}>y$ with $J$ arbitrarily large. Choose a finite $F\subseteq A_Y$ with $\delta(F)>1-1/J$. All its generators exceed $Y$. Lemma 7 gives a function $P=\sum_d \gamma_d d\mathbf{1}_{d\mid Z}$ supported on the allowed indices with $\|P-1\|_2=o(1)$. Thus $\mathbb{E} P\to1$ and $\mathbb{E} P^2\to1$. The weights $w_d=\gamma_d/\mathbb{E} P$ satisfy (9) for large $J$. Both directions work with the stated replacement of the constant two.

$\square$

## 6. Why generator weights alone need not suffice

The following example distinguishes (9) from a test using only the original generators. For each $j\ge1$ choose a finite prime set $P_j$, the sets pairwise disjoint and in increasing order, with
$$
 2m_j\le\sum_{p\in P_j}p^{-1}\le 2m_j+1,\qquad m_j=2^{j+4}.
$$
This is possible by divergence of the reciprocal prime series. Take $A_j$ to be all products of exactly $m_j$ distinct primes in $P_j$, and $A=\bigcup_j A_j$. In block $j$ the number of selected primes has mean at least $2m_j$ and variance at most $2m_j+1$. Chebyshev's inequality shows $\delta(A_j)\to1$, whence $A$ is Behrend.

For finitely supported weights on the generators themselves with sum one, let $s_j=\sum_{d\in A_j} w_d$ and $z_p=\sum_{d:\,p\mid d}w_d$. From $\gcd(d,e)=\sum_{q\mid d,\ q\mid e}\varphi(q)$, keeping only prime terms gives
$$
 \sum_{d,e} w_dw_e\gcd(d,e)
 \ \ge\ \sum_j\sum_{p\in P_j}(p-1)z_p^2
 \ \ge\ \sum_j\frac{m_j^2s_j^2}{\sum_{p\in P_j}1/(p-1)}
 \ \ge\ \frac16\sum_j m_j s_j^2.
$$
Here $\sum_{p\in P_j}z_p=m_j s_j$, and no positivity of the weights is needed. If only blocks $j\ge J$ occur, the last expression is at least $(6\sum_{j\ge J}1/m_j)^{-1}\to\infty$. The enlarged support in Corollary 6 therefore matters, even with signed weights. This example makes no assertion about optimality of $c$.

## Related Work

The logarithmic scale in (1) is familiar from the classical Dickman–de Bruijn estimate [8, Eq. (1.8)] and estimates for the linear sieve [9, Eq. (2.11)]. Theorem 1 concerns a different quantity: the supremum of the error of the truncated gcd-matrix bound over arbitrary finite generator sets and cutoffs $N$. Its uniform estimate, matching lower bound and generator-relative consequence are the focus of this note.

## AI Usage

OpenAI Dot developed and checked the argument and drafted the note for Math Not Slop. Alexey Kravatskiy directs the project and curates its results.

## AI Reviewers

An independent OpenAI Dot review on 30 December 2026 checked the proof, historical statement and related literature. The review identified the classical Gallot–Kounias attribution and recommended clarifying the scope of the quantitative result.

## References

1. H. Davenport and P. Erdős, [On sequences of positive integers](https://www.renyi.hu/~p_erdos/1936-04.pdf), Acta Arith. **2** (1936), 147–151. [DOI](https://doi.org/10.4064/aa-2-1-147-151).
2. P. Erdős, [Some unconventional problems in number theory](https://www.numdam.org/item/AST_1979__61__73_0/), Astérisque **61** (1979), 73–82.
3. R. R. Hall and G. Tenenbaum, [On Behrend sequences](https://tenenb.perso.math.cnrs.fr/PPP/Behrend.pdf), Math. Proc. Cambridge Philos. Soc. **112** (1992), 467–482.
4. W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, [A divisor-closed criterion for Behrend sequences](https://hexagonmath.org/pdf/2611.00747v1), Hexagon 2611.00747v1 (November 2026).
5. G. Tenenbaum, [Some of Erdős' unconventional problems in number theory, thirty-four years later](https://doi.org/10.1007/978-3-642-39286-3_23), *Erdős Centennial*, Bolyai Soc. Math. Stud. **25** (2013), 651–681; corrected version [arXiv:1908.00488v1](https://arxiv.org/abs/1908.00488v1) (2019).
6. E. G. Kounias, [Bounds for the probability of a union, with applications](https://doi.org/10.1214/aoms/1177698049), Ann. Math. Statist. **39** (1968), 2154–2158.
7. S. Gallot, [A bound for the maximum of a number of random variables](https://doi.org/10.2307/3212139), J. Appl. Probab. **3** (1966), 556–558.
8. N. G. de Bruijn, [The asymptotic behaviour of a function occurring in the theory of primes](https://pure.tue.nl/ws/files/2416706/597496.pdf#page=3), J. Indian Math. Soc. (N.S.) **15** (1951), 25–32.
9. H. Iwaniec, [Rosser's sieve](https://doi.org/10.4064/aa-36-2-171-202), Acta Arith. **36** (1980), 171–202.
10. T. Browning and M. Verzobio (with an appendix by S. Bettin), [Strong divisibility sequences and sieve methods](https://doi.org/10.1112/mtk.12269), Mathematika **70** (2024), e12269; [arXiv:2402.19301](https://arxiv.org/abs/2402.19301).
