# Sharp logarithmic count of successive-prime-power representations (1997)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Problem and result

Bob Silverman's Problem 97:10 (2) in the [1997 Western Number Theory problem list, p. 5](https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-1997.pdf#page=5) asks for the asymptotic number of representations


$$
N=\sum_{j=1}^{L}p_j^{\alpha_j},\qquad \alpha_j\in\mathbb Z_{\ge1},
$$


where $p_j$ is the $j$-th prime and $L$ is arbitrary.

**Theorem.** Let $R(N)$ be the number of ordered exponent vectors of any finite positive length $L$ with the stated representation. With natural logarithms and


$$
J=\int_0^\infty \frac{u^2}{1+e^{u^2}}\,du
=\frac{\sqrt\pi}{4}\bigl(1-2^{-1/2}\bigr)\zeta(3/2),
$$


we have


$$
\log R(N)\sim 3(3J)^{2/3}\frac{N^{1/3}}{(\log N)^{2/3}}.
$$


In particular every sufficiently large integer has representations, and the growth is determined to relative error $o(1)$ in its logarithm.

## Proof

Write $w_p=p^2-p$, $S_L=\sum_{j\le L}p_j$. For any representation with fixed $L$, the nonnegative increments $p_j^{\alpha_j}-p_j$ sum to $N-S_L\le N$.

### An exact subset-sum interval

First we record a simple exact subset-sum interval. For every prime $P\ge53$, all even integers between $2062$ and $\sum_{p\le P}w_p-2062$ are sums of distinct $w_p$ with $p\le P$. For $P=53$, the weights $w_p/2$ are


$$
1,3,10,21,55,78,136,171,253,406,465,666,820,903,1081,1378.
$$


Their sum is 6447. For the polynomial $\prod(1+x^{w_p/2})$, the coefficient-support interval $[1031,5416]$ is complete. An explicit finite verification, involving only addition of nonnegative integers, is to initialize $B_0=\{0\}$ and use $B_i=B_{i-1}\cup(B_{i-1}+a_i)$ for the displayed weights $a_i$; then $B_{16}\cap[1031,5416]$ has 4386 elements. Equivalently, $\sum_{i=1031}^{5416}1_{i\in B_{16}}=4386$. The interval in original units has width 8770, exceeding $3\cdot53^2$.

If an even interval of width $D\ge3P^2$ is covered and $Q$ is the next prime, Nagura's theorem gives $Q<6P/5$ for $P\ge53$ ([Nagura, 1952](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_pdf)). The untranslated and translated even intervals by $w_Q$ overlap in the even lattice since $w_Q<D$. Their union extends the upper endpoint by $w_Q$, and its width is


$$
D+w_Q\ge3P^2+Q^2-Q\ge3Q^2
$$


because $2Q^2+Q< (72/25)P^2+(6/5)P<3P^2$ for $P\ge53$. Induction proves the claim. In particular with any cutoff $x\ge53$, the same interval holds for primes $\le x$, taking $P$ the largest such prime.

### Prime-number-theorem estimates

We use the following prime-number-theorem estimates as $Y\to\infty$, with $t=Y^{-2}$:


$$
F(t):=\sum_p\log(1+e^{-tw_p})\sim I\,Y/\log Y,\qquad
M(t):=\sum_p\frac{w_p}{1+e^{tw_p}}\sim J\,Y^3/\log Y,
$$


where $I=\int_0^\infty\log(1+e^{-u^2})du=2J$ by integration by parts. Also


$$
\sum_pw_p^2e^{-tw_p}=O(Y^5/\log Y).
$$


Here is a justification of all three estimates and the truncations used below. On fixed $0<a<b<\infty$, the normalized prime counting measures $(\log Y)/Y\sum_p\delta_{p/Y}$ converge to Lebesgue measure on $[a,b]$, by the prime number theorem. The summands after division by their respective weights $1,Y^2,Y^4$ converge uniformly on each such interval to the continuous limiting integrands. For $p\le aY$, the first normalized sum is bounded by $\log2$ times the normalized prime count, while the other two have extra factors $a^2$ and $a^4$; their limsup tends to zero as $a\downarrow0$. For $p\ge bY$, the inequality $w_p\ge p^2/2$, the upper estimate $\pi(x)\ll x/\log x$, and dyadic intervals $[2^jbY,2^{j+1}bY]$ bound the normalized sums by constants times
$\sum_{j\ge0}(2^{j+1}b)^{k+1}e^{-(2^jb)^2/2}$, for $k=0,2,4$. These tend to zero as $b\to\infty$ and also give the variance estimate. These arguments justify the same estimates with any fixed cutoffs $\epsilon Y,KY$, and $\sum_{p\le\epsilon Y}w_p\sim (\epsilon Y)^3/(3\log Y)$, by partial summation, for fixed $\epsilon>0$. The value of $J$ follows by integrating the absolutely integrable summed exponential series $1/(1+e^{u^2})=\sum_{r\ge1}(-1)^{r-1}e^{-ru^2}$ (the weighted integrals have absolute sum proportional to $\sum r^{-3/2}$).

Choose $t=t_N>0$ so that $M(t)=N$. The function $M$ is continuous and strictly decreasing from infinity to zero, by the estimates and uniform convergence away from $t=0$. Thus $Y=t^{-1/2}\to\infty$, and


$$
N\sim JY^3/\log Y,\qquad \log Y\sim\tfrac13\log N,\qquad
\frac{Y}{\log Y}\sim \frac{3}{(3J)^{1/3}}\frac{N^{1/3}}{(\log N)^{2/3}}.
$$



### Upper bound

For the upper bound we allow all primes independently for each fixed length. Since the contribution of any exponent vector with increment sum at most $N$ to its tilted generating product is at least $e^{-tN}$, and $L\le N$,


$$
R(N)\le N e^{tN}\prod_p\left(1+\sum_{a\ge2}e^{-t(p^a-p)}\right).
$$


The logarithm of this product is $F(t)+o(Y/\log Y)$. Indeed the excess is nonnegative and at most
$\sum_p\sum_{a\ge3} e^{-p^a/(2Y^2)}$.
For $3\le a\le B=\lceil 6\log_2Y\rceil$, replace primes by integers $m\ge2$; the decreasing-integrand bound gives


$$
\sum_{m\ge2}e^{-m^a/(2Y^2)}
\le\int_1^\infty e^{-x^a/(2Y^2)}dx
\le (2Y^2)^{1/a}\Gamma(1+1/a)=O(Y^{2/3})
$$


uniformly. Hence the sum over these exponents is $O(Y^{2/3}\log Y)$. For $a>B$, use $m^a\ge2^{a-3}m^3$ and $m^3\ge m$ to bound the integer sum by $e^{-2A}/(1-e^{-A})$, $A=2^{a-3}/(2Y^2)$. These $A$'s double and start at order $Y^4$, so their sum is exponentially small. This proves the claimed logarithmic product estimate. As $\log N=o(Y/\log Y)$, the upper estimate is


$$
\log R(N)\le (I+J+o(1))Y/\log Y.
$$



### Lower bound

For the matching lower bound we construct exact representations using only exponents 1 and 2. Fix $0<\epsilon<1/2$; later let it decrease to zero. Reserve all primes $p\le\epsilon Y$ as a buffer, whose total weight is $B_Y=\sum_{p\le\epsilon Y}w_p\sim\epsilon^3Y^3/(3\log Y)$. Write $M_{\mathrm{small}}$ for their contribution to $M(t)$. Since $0\le tw_p\le\epsilon^2$, each Bernoulli parameter is between $1/(1+e^{\epsilon^2})>1/3$ and $1/2$. Hence $B_Y/3\le M_{\mathrm{small}}\le B_Y/2$. Choose $K>1$ sufficiently large that $M_{\mathrm{tail}}=\sum_{p>KY}w_p/(1+e^{tw_p})\le B_Y/12$ for all sufficiently large $Y$; this follows from the tail estimate above for fixed $\epsilon$.

Let $L$ be either $\pi(KY)$ or $\pi(KY)+1$, choosing $S_L\equiv N\pmod2$. This is possible since the next prime is odd for large $N$. The largest involved prime is $O(KY)$, by Nagura (or the prime number theorem), so $S_L=O_K(Y^2/\log Y)=o(B_Y)$. Primes in the interval $\epsilon Y<p\le KY$ form the main block. Independently include each in a random subset $A$ with probability $1/(1+e^{tw_p})$. Its sum $X=\sum_{p\in A}w_p$ has expectation


$$
m=M(t)-M_{\mathrm{small}}-M_{\mathrm{tail}}=N-M_{\mathrm{small}}-M_{\mathrm{tail}}.
$$


Its variance is at most $\sum_p w_p^2e^{-tw_p}=O(Y^5/\log Y)$. Choose $h_Y=N(Y/\log Y)^{-1/4}$. Then $h_Y=o(N)$, hence $h_Y=o(B_Y)$ for fixed $\epsilon$, and $\operatorname{Var}(X)/h_Y^2=O((Y/\log Y)^{-1/2})\to0$. Chebyshev gives probability $1-o(1)$ for $|X-m|\le h_Y$.

On that event the residual $D=N-S_L-X$ is even and belongs to $[B_Y/4,3B_Y/4]$ eventually: its expected center is $M_{\mathrm{small}}+M_{\mathrm{tail}}-S_L$, between $B_Y/3-o(B_Y)$ and $7B_Y/12$. The interval lemma gives an exact distinct subset of buffer primes with sum $D$, for large $Y$. Assign exponent 2 to the primes in that subset and in $A$, exponent 1 to all other primes up to $p_L$. Thus every good $A$ yields an exact representation of $N$; different $A$'s cannot yield the same exponent vector, since the main block is disjoint from the buffer. No independence of the chosen buffer representation is required.

The probability of a given main-block subset $A$ is


$$
e^{-tX}/Z,\qquad
\log Z=\sum_{\epsilon Y<p\le KY}\log(1+e^{-tw_p}).
$$


On the good event $X\ge m-h_Y$. Consequently its number of subsets, and hence $R(N)$, is at least $(1-o(1))Z e^{t(m-h_Y)}$. Thus


$$
\log R(N)\ge \log Z+tm-th_Y+o(1).
$$


Here $th_Y=o(Y/\log Y)$. For fixed $\epsilon,K$, the normalized limit of the first two terms is


$$
\lim_{Y\to\infty}\frac{\log Y}{Y}(\log Z+tm)
=\int_\epsilon^K\left[\log(1+e^{-u^2})+\frac{u^2}{1+e^{u^2}}\right]du.
$$


For each $\epsilon$ one may take $K$ arbitrarily large subject to the stated tail bound; hence the integral approaches $I+J$ as $\epsilon\downarrow0$, $K\uparrow\infty$. This yields the matching lower limit, independently of the parity of $N$. Combining both bounds gives $\log R(N)\sim (I+J)Y/\log Y=3JY/\log Y$, which is the claimed formula.

## Related work and scope

The 1998 problem list [Croot's solution, p. 2](https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-1998.pdf#page=2) credits Ernie Croot with proving that 33 is the largest unrepresentable integer, using the increments $p^2-p$ and a finite interval beginning at 2062. That proof concerns existence (part 1), not the number of representations. Here the exact interval extends almost to the sum of all increments below a cutoff, permitting a small-prime block to supply a large specified remainder. Asymptotic partition methods include [Roth–Szekeres (1954)](https://doi.org/10.1093/qmath/5.1.241), the distinct-prime saddle-point estimates of [Murthy–Brack–Bhaduri (2019, revised 2021)](https://arxiv.org/abs/1904.02776v3), and [Gafni's prime-power partition asymptotics (2021)](https://doi.org/10.1112/mtk.12082). Those models do not impose an initial block of primes with independent positive exponents. The result here determines the leading logarithmic constant, not a multiplicative asymptotic equivalent and not the individual exponents and length in part (3).

## AI Usage

OpenAI Dot developed the counting argument using exponential tilting and the small-prime subset-sum interval.

## AI Reviewers

An independent OpenAI Dot agent verified the full mathematical argument, the exact finite interval, the primary sources, and the scoped priority comparison.
