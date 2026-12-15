# The discrepancy of divisor logarithms modulo one

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For almost all positive integers $n$, the unnormalized discrepancy of the fractional parts of $\log d$, as $d$ ranges over the divisors of $n$, has logarithm $\omega(n)\log(4/\pi)+O(\log\log\log n)$. This proves that the exponent in the Hall–Kátai bound is sharp. It answers a question of Hall and disproves Tenenbaum's conjecture at exponent one. The lower bound comes from a single integer frequency chosen by a truncated second moment. Dividing the corresponding Fourier coefficient by the frequency cancels the cost of finding such a coefficient.

## 1. The discrepancy exponent

Write $\tau(n)$ for the number of positive divisors of $n$, and $\omega(n)$ and $\Omega(n)$ for the numbers of prime factors without and with multiplicity. All logarithms are natural. For a real function $f$ on the positive integers put
$$
 \Delta(n;f)=\sup_{0\le u\le v\le1}
 \left|\#\{d\mid n:u<\{f(d)\}\le v\}-(v-u)\tau(n)\right|.
$$
Set $D(n)=\Delta(n;\log)$ and $A=4/\pi$. No averaging over the divisors is implicit in $D$.

**Theorem 1.** For almost all positive integers $n$ in natural density,
$$
\log D(n)=\omega(n)\log A+O(\log\log\log n).\tag{1}
$$
In particular,
$$
 D(n)=(\log n)^{\log A+o(1)}=\tau(n)^{(\log A)/\log 2+o(1)}.
$$

Hall [3, after (3)] asked whether the term $\log(4/\pi)$ could be removed from the exponent in the upper bound of Hall [2] and Kátai [4]. The answer is no. Even with the one-sided maximum $D^+(n)$ in Hall's (2), the exponent is unchanged: $D^+(n)\le D(n)\le 2D^+(n)+1$. Indeed, a deficit is balanced by the excess on at most two complementary intervals and possibly the point at zero. Only $d=1$ has integral logarithm, by the transcendence of $e$.

Tenenbaum [5, conjecture following (2.19), Corollary 11] considered the infimum $\ell(\alpha)$ of the $\xi$ for which $\Delta(n;(\log)^\alpha)<\tau(n)^\xi$ on a set of logarithmic density one. He conjectured $\ell(\alpha)=\max\{0,1-\alpha/(1-\log 2)\}$, singling out $\alpha=1$. A set of natural density one has logarithmic density one, so Theorem 1 gives
$$
 \ell(1)=\frac{\log(4/\pi)}{\log 2}=0.34850\ldots,
$$
rather than zero. We make no claim here for other values of $\alpha$.

## 2. A frequency with a large Fourier coefficient

Put $e(t)=\exp(2\pi i t)$ and $S_h(n)=\sum_{d\mid n}e(h\log d)$ for integers $h\ge1$. We use the bounds
$$
|S_h(n)|\le2\pi hD(n),\qquad
 D(n)\ll\frac{\tau(n)}{Q}+\sum_{k=1}^{Q}\frac{|S_k(n)|}{k}
 \quad(Q\ge1).\tag{2}
$$
For the first, integrate $2\pi i h e(ht)$ against the difference between the number of points in $(t,1)$ and $(1-t)\tau(n)$ over $0\le t\le1$. The integral is $S_h(n)$ and the difference is bounded by $D(n)$, taking the upper endpoint to $1$ from below. The second is the Erdős–Turán inequality [1]; endpoint conventions for the supremum agree by passage to one-sided limits and complementation on the circle.

The sums $S_h$ are multiplicative. The factor at a prime of multiplicity one has modulus $A W(h\log p)$, where
$$
 W(t)=|1+e(t)|/A,\qquad \int_{\mathbb{T}}W(t)\,dt=1,\quad
 \mathbb{T}=\mathbb R/\mathbb Z.
$$
For a fixed frequency this product can be much smaller than its mean. We test many frequencies, choosing how many by the size of the product under the probability measure $W(t)\,dt$.

**Lemma 2.** Let $x_1,\dots,x_m$ be independent uniform points of $\mathbb{T}$. Write
$$
 Y_h=\prod_{j=1}^m W(hx_j),\qquad
 \psi(t)=\max\{0,1-|t|\},\qquad d_0=\int_{\mathbb{T}}W\log W>0.
$$
There is a real $c_m=d_0m+O(\sqrt m)$ such that
$$
 T_h=Y_h\psi(\log Y_h-c_m),\qquad
 \mathbb{E} T_h=\mu_m\gg m^{-1/2}
$$
for every positive integer $h$, with $T_h=0$ at $Y_h=0$. Moreover $0\le T_h\le\exp(c_m+1)$. If $r=\max(h,k)/\gcd(h,k)\ge m^5$, then
$$
\mathbb{E}(T_hT_k)=\mu_m^2+O(m/r).\tag{3}
$$

*Proof.* Strict convexity gives $d_0>0$, and $d_0\le\log(\pi/2)$ since $W\le\pi/2$. Under $W(t)\,dt$, the random variable $\log W$ has finite variance because $u(\log u)^2$ is bounded on $(0,\pi/2]$. A sum of $m$ independent copies lies within $O(\sqrt m)$ of $d_0m$ with probability at least $1/2$. A unit interval in this range carries probability $\gg1/\sqrt m$. Take $c_m$ to be its center. Multiplication by $h$ preserves uniform measure. Weighting by $Y_h$ therefore gives the stated sum of copies of $\log W$, and $\psi$ is at least $1/2$ throughout the chosen interval after centering. The support of $\psi$ gives the upper bound.

To check (3), first consider one coordinate with uniform $x$. Divide $h,k$ by their greatest common divisor and exchange them if needed. Then $(hx,kx)$ has, up to this exchange, the law of $(rt,st)$ for uniform $t$, with $(r,s)=1$. Conditional on $rt$ modulo one, $st$ is uniform on a translate of the grid of $r$ equally spaced points. Its average against a Lipschitz function differs from the uniform integral by at most the Lipschitz constant divided by $r$. In particular
$$
 \mathbb{E}[W(hx)W(kx)]=1+O(1/r).
$$

Replace each coordinate pair in turn by two independent uniform points. The function $u\mapsto u\psi(\log u-c_m)$, extended by zero, is $2$-Lipschitz and bounded by $u$ on $[0,\infty)$. Thus, with the pairs $(u_j,v_j)$ for $j\ne i$ held fixed, the Lipschitz constant of $T_hT_k$ in either member of the $i$th pair is at most
$$
 C\prod_{j\ne i}W(u_j)W(v_j).
$$
This product has expectation at most $(1+C'/r)^{m-1}\ll1$, regardless of the pairs already replaced. The expected error is $O(1/r)$ at each replacement. The final expectation is $\mu_m^2$ by independence.

$\square$

## 3. Sampling prime factors with reciprocal weights

Let $X$ tend to infinity and put
$$
 L=\log\log X,\qquad B=L^4,\qquad Y=\exp B,\qquad
 Q=\lceil\exp(2L)\rceil.
$$
For every prime $p\le X$ choose the integer $v_p$ independently with
$\mathbb{P}(v_p=a)=(1-1/p)p^{-a}$ for $a\ge0$. The resulting integer $n=\prod_{p\le X}p^{v_p}$ has probability mass $1/(nU_X)$ on its support, where
$$
 U_X=\prod_{p\le X}(1-1/p)^{-1}\asymp\log X
$$
by Mertens' theorem. In particular a failure probability $o(1)$ implies that the sum of $1/n$ over the failures with $n\le X$ is $o(\log X)$. The model itself is not conditioned on $n\le X$.

Write $b=\prod_{p\le Y}p^{v_p}$ and $m=\#\{Y<p\le X:v_p>0\}$. With probability $1-o(1)$,
$$
\Omega(b)\le10\log L,\qquad |m-L|\le L^{2/3}/2,\qquad
 v_p\le1\quad(Y<p\le X).\tag{4}
$$
Indeed, $\mathbb{E}\Omega(b)=4\log L+O(1)$ and its variance is $O(\log L)$, by summing the means $1/(p-1)$ and variances $p/(p-1)^2$. Also
$$
 \mathbb{E} m=K:=\sum_{Y<p\le X}\frac1p=L-4\log L+O(1),\qquad
 \operatorname{Var}m\le K.
$$
Use Chebyshev's inequality and $\sum_{p>Y}p^{-2}\ll1/Y$.

Conditional on $b,m$ and on $v_p\le1$ above $Y$, the unordered set of the $m$ large primes has probability proportional to the product of their reciprocals. Thus it can be sampled by $m$ independent draws with masses $1/(pK)$ among $Y<p\le X$, conditioned to be distinct. The probability of a collision before conditioning is at most $m^2/(YK)=o(1)$. All moment estimates below are for independent draws. We condition only after establishing events of probability $1-o(1)$.

**Lemma 3.** Let $x_j=\{\log p_j\}$ for these independent draws, with $m\le2L$. Let $F\ge0$ on $\mathbb{T}^m$ have supremum and separate Lipschitz constants bounded by $\exp(CL)$ for a fixed $C$. Uniformly in these functions,
$$
\mathbb{E} F(x_1,\ldots,x_m)
  =(1+O(L^{-4}))\int_{\mathbb{T}^m}F+O(\exp(-cL^2))\tag{5}
$$
for some absolute $c>0$ and all sufficiently large $X$ depending on $C$.

*Proof.* For one coordinate and any periodic Lipschitz $f$, the prime number theorem with classical error term gives
$$
 \mathbb{E} f(x_1)=\frac1K\int_B^{\log X} f(u)\frac{du}{u}
 +O\big((\|f\|_\infty+\operatorname{Lip} f)\exp(-c_1L^2)\big).
$$
Indeed, apply partial summation to $f(\log z)/z$ on $(Y,X]$ with $\pi(z)-\operatorname{Li}(z)\ll z\exp(-c_2\sqrt{\log z})$. The error before division by $K$, apart from the norm of $f$, is bounded by a constant times
$$
 \exp(-c_2\sqrt B)+\int_B^\infty\exp(-c_2\sqrt u)\,du
 \ll\exp(-c_1L^2).
$$
For $f=1$ this also gives $K=\log((\log X)/B)+O(\exp(-c_1L^2))$.
The integral with the factor $1/K$ is integration on $[0,1)$ against
$$
 \rho(t)=\frac1K\sum_{B<j+t\le\log X}\frac1{j+t}
 =1+O(1/(KB))=1+O(L^{-5}).
$$
The sum over integers $j$ differs from the corresponding integral by $O(1/B)$ uniformly in $t$, by monotonicity. Replacing the discrete measures one coordinate at a time by $\rho(t)\,dt$ costs $O(m\exp(CL-c_1L^2))$ in total, since their product masses are bounded. Comparison of the product density with $1$ now gives (5). Crucially, the error $O(L^{-4})$ is relative and does not multiply the frequencies.

$\square$

## 4. Upper and lower bounds at the same scale

**Proposition 4.** There exists an absolute $c_*>0$ such that the set $\mathcal{G}_X$ of positive integers $a\le X$ satisfying
$$
\begin{aligned}
 |\omega(a)-L|&\le L^{2/3},&
 2^{\omega(a)}\le\tau(a)&\le 2^{\omega(a)}L^7,\\
 \sum_{k=1}^Q\frac{|S_k(a)|}{k}&\le A^{\omega(a)} L^{10},&
 \max_{1\le h\le\exp(3L)}\frac{|S_h(a)|}{h}
 &\ge c_* A^{\omega(a)}L^{-64}
 \end{aligned}\tag{6}
$$
has complement of reciprocal weight $\sum_{a\le X,\ a\notin\mathcal{G}_X}1/a=o(\log X)$.

*Proof.* Fix $b,m$ in the range (4) and initially make independent prime draws. The functions $Y_h,T_h,T_hT_k$ of Lemma 2 satisfy Lemma 3 uniformly for $1\le h,k\le\exp(3L)$: use $W\le\pi/2$, its bounded Lipschitz constant, $m\le2L$, and the $2$-Lipschitz truncation. In particular $\mathbb{E} Y_h=1+o(1)$, so Markov's inequality gives
$$
 \sum_{h=1}^Q Y_h/h\le L^3
$$
with probability $1-o(1)$.

For the lower bound set $H=\lceil\exp(c_m)m^{60}\rceil$. Since $0<d_0\le\log(\pi/2)$, $H$ grows exponentially in $m$ but is at most $\exp(3L)$ for all large $X$. Let $\mathcal{J}$ be the integers $1\le h\le H$ such that
$$
 \|h\log p\|\le 1/(6v_p)\qquad(p\mid b),
$$
where $\|t\|$ is distance to the nearest integer. For these $h$, the sums $\sum_{j=0}^{v_p}e(jh\log p)$ have real part at least $(v_p+1)/2$, so $|S_h(b)|\ge1$. Partition the torus indexed by $p\mid b$ into
$$
 M=\prod_{p\mid b}6v_p\le 6^{\Omega(b)}\le L^{18}
$$
boxes of the corresponding side lengths. Among the $H+1$ points $(j\log p\bmod1)_{p\mid b}$ for $0\le j\le H$, at least $(H+1)^2/(2M)-(H+1)/2$ unordered pairs lie in common boxes by Cauchy–Schwarz. Their positive index differences belong to $\mathcal{J}$, and each occurs at most $H+1$ times. Hence $|\mathcal{J}|\gg H/L^{18}$.

Put $Z=\sum_{h\in\mathcal{J}} T_h$. By (5), $\mathbb{E} Z=(1+o(1))|\mathcal{J}|\mu_m$. For pairs with $r=\max(h,k)/\gcd(h,k)\ge m^5$, equations (3) and (5) give
$$
 \mathbb{E}(T_hT_k)=\mu_m^2+o(m^{-1})
$$
uniformly. There are at most $Hm^{10}$ ordered pairs with $r<m^5$, by choosing the reduced pair and its common factor. For each such pair, including the diagonal, $\mathbb{E}(T_hT_k)\le\exp(c_m+1)\mathbb{E} T_h\ll\exp(c_m)\mu_m$. Thus
$$
 \frac{\mathbb{E} Z^2}{(\mathbb{E} Z)^2}
 \le1+o(1)+O\left(\frac{H m^{10}\exp(c_m)}{|\mathcal{J}|^2\mu_m}\right)
 =1+o(1),
$$
since $m\asymp L$, $\mu_m\gg m^{-1/2}$, and $10+36+1/2<60$. It follows that $Z>0$ with probability $1-o(1)$. Hence some $h\in\mathcal{J}$ has $Y_h\ge\exp(c_m-1)$.

Both conclusions persist on conditioning the primes to be distinct. Now $a=b\prod_{j=1}^m p_j$ has
$$
 |S_k(a)|=|S_k(b)| A^m Y_k,\qquad
 \tau(a)=2^m\tau(b),\qquad \tau(b)\le 2^{\Omega(b)}\le L^7.
$$
The upper estimate follows. For the chosen $h$ we obtain
$$
 |S_h(a)|/h\ge A^m\exp(c_m-1)/H
 \gg A^m m^{-60}\gg A^{\omega(a)}L^{-64},
$$
using $\omega(b)\le10\log L$. The other inequalities in (6) follow from (4). All failure probabilities are uniform in the indicated range for $b,m$, so harmonic sampling proves the proposition.

$\square$

## 5. Transfer to natural density

**Lemma 5.** Uniformly for $Y\le R\le X$ and integers $1\le h\le\exp(3L)$,
$$
\sum_{\substack{Y<p\le R\\ |1+e(h\log p)|<L^{-2}}}\log p
 \ll R/L^2.\tag{7}
$$

*Proof.* In each unit interval $j\le u<j+1$ the set $|1+e(hu)|<L^{-2}$ has length $O(L^{-2})$ and is a union of $O(h)$ intervals, since $h$ is a positive integer. Intersect with $\log Y<u\le\log R$. Under $z=\exp u$, the total length becomes $O(\exp(j+1)/L^2)$. By the prime number theorem for $\sum_{p\le z}\log p$, the sum over these intervals differs from their total length by
$$
 O\big(h\exp(j+1-c\sqrt j)\big)\ll\exp(j+1)/L^2,
$$
uniformly since $j\ge L^4-1$. The error also absorbs any endpoint primes. Summing the geometric series proves (7).

$\square$

*Proof of Theorem 1.* For each $a\in\mathcal{G}_X$ fix one maximizing frequency $h(a)$ in (6). Call a pair $(a,p)$ admissible if
$$
 a\in\mathcal{G}_X,\quad Y<p\le X/a,\quad p\nmid a,\quad
 |1+e(h(a)\log p)|\ge L^{-2}.
$$
If $n=ap$ for even one admissible pair, then
$$
 S_k(n)=S_k(a)(1+e(k\log p)),\qquad
 \omega(n)=\omega(a)+1,\qquad\tau(n)=2\tau(a).
$$
In (2) we lose at most a factor $2$ in the sum for the upper bound. Also $\tau(n)/Q\le 2\cdot 2^{2L}L^7/Q=o(1)$. For the lower bound apply (2) at $h(a)$. We obtain
$$
A^{\omega(n)}L^{-66}\ll D(n)\ll A^{\omega(n)}L^{10}.\tag{8}
$$

It remains to bound the number of $n$ without such a pair. Let $\mathcal B$ be the set of these integers in $(\sqrt X,X]$. For each $n\in\mathcal B$ expand its full weight $\log n=\sum_{p\mid n}v_p(n)\log p$. A prime $p>Y$ occurring just once has $a=n/p$ outside $\mathcal{G}_X$, or else fails the last condition of admissibility. Therefore
$$
\begin{aligned}
 \tfrac12|\mathcal B|\log X
 &\le \sum_{n\in\mathcal B}\log n\\
 &\le \sum_{n\le X}\sum_{p\le Y}v_p(n)\log p
   +\sum_{n\le X}\sum_{\substack{p>Y\\p^2\mid n}}v_p(n)\log p\\
 &\quad+\sum_{\substack{a\le X\\a\notin\mathcal{G}_X}}\sum_{p\le X/a}\log p
   +\sum_{a\in\mathcal{G}_X}
     \sum_{\substack{Y<p\le X/a\\ |1+e(h(a)\log p)|<L^{-2}}}\log p .
\end{aligned}
$$
The first term includes every prime factor of every $Y$-smooth integer. It is at most $X\sum_{p\le Y}\log p/(p-1)\ll X\log Y=XL^4$. For the second, the sum of $v_p(n)$ over multiples of $p^2$ is at most $2X/p^2+\sum_{j\ge3}X/p^j\ll X/p^2$. Hence the second term is $o(X)$. By Chebyshev's prime bound and Proposition 4, the third is $o(X\log X)$. In the fourth term the frequency is fixed before summing over $p$. Lemma 5 bounds this term by $O(X\sum_{a\le X}1/(aL^2))=o(X\log X)$, with no summation over possible frequencies. It follows that $|\mathcal B|=o(X)$.

Discarding $n\le\sqrt X$ costs another $o(X)$ integers. On the remaining range $\log\log n=L+O(1)$, and (8) gives (1). Moreover (6) at $a$ gives $\omega(n)=L+O(L^{2/3})$ and $\log\tau(n)=\omega(n)\log2+O(\log L)$, proving both exponent statements.

$\square$

## AI Usage

OpenAI Dot developed and checked the argument and drafted the note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. P. Erdős and P. Turán, On a problem in the theory of uniform distribution, I and II, Proc. Koninkl. Ned. Akad. Wetensch. **51** (1948), 1146–1154 and 1262–1269.
2. R. R. Hall, [Sums of imaginary powers of the divisors of integers](https://academic.oup.com/jlms/article-abstract/s2-9/4/571/908076), J. London Math. Soc. (2) **9** (1975), 571–580.
3. R. R. Hall, [Uniform upper bounds for the complex divisor function](https://doi.org/10.1017/S0305004100069310), Math. Proc. Cambridge Philos. Soc. **108** (1990), 421–427.
4. I. Kátai, The distribution of divisors (mod 1), Acta Math. Acad. Sci. Hungar. **27** (1976), 149–152.
5. G. Tenenbaum, [Uniform distribution on divisors and Behrend sequences](https://tenenb.perso.math.cnrs.fr/PPP/Udd+Behrend.pdf), Enseign. Math. **42** (1996), 153–197. See pp. 1, 13 and 30 of the author's version.
