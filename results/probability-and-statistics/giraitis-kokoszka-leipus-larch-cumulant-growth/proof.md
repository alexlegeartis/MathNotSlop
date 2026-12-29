# Failure of the long-memory fourth-cumulant bound for LARCH squares (2001)

Alexey Kravatskiy

Research led by OpenAI Dot.

Research led by OpenAI Dot

## The conjecture

In the linear ARCH (LARCH) model, $R_t=\epsilon_t\sigma_t$, where $\sigma_t=\alpha+\sum_{j\ge1} b_j R_{t-j}$ and the innovations are independent, identically distributed, centered and of unit variance. For $b_j\sim c j^{d-1}$, $0<d<1/2$, the centering $Y_t=R_t^2-\mathbb E R_t^2$ has covariance asymptotic to a positive constant times $k^{2d-1}$ and a fractional Brownian functional limit under a suitable smallness condition. Giraitis, Kokoszka and Leipus (2001), [Example 3.2 and equation (3.4), p. 1042](https://www.long-memory.com/returns/GiraitisKokoszkaLeipus2001.pdf#page=11), conjectured the additional bound


$$
\sup_{h\in\mathbb Z}\sum_{r,s=-N}^{N}
  |\operatorname{Cum}(Y_h,Y_r,Y_s,Y_0)|=O(N^{2d}). \tag{Q}
$$


The same question is explicitly reposed in [Giraitis et al. (2003), pp. 272, 277–278](https://www.gillesteyssiere.net/papers/gklt_joe.pdf#page=14), where the Gaussian smallness threshold is $7(\mathbb E\epsilon_0^4)^{1/2}\sum_j b_j^2<1$, and [Berkes et al. (2006), Example 3.3](https://arxiv.org/pdf/math/0607803v1#page=12), equation (2.10), with Hurst parameter $H=d+1/2$.

## 2. Result

Fix any $d\in(0,1/2)$. Let the innovations $(\epsilon_t)_{t\in\mathbb Z}$ be independent standard Gaussian variables, the intercept be $1$, and


$$
b_j=cj^{d-1}\quad(j\ge1),\qquad
 b=\sum_{j\ge1}b_j^2<1/100
$$


where $c>0$ can be arbitrarily small. For the stationary causal LARCH process


$$
R_t=\epsilon_t\left(1+\sum_{j\ge1}b_jR_{t-j}\right),
 \qquad Y_t=R_t^2-\mathbb E R_t^2,
$$


the squared returns have a finite fourth moment, the expected long-memory covariance asymptotic and the expected fractional-Brownian functional limit. Nevertheless, for some $C=C(d,c)>0$ and all sufficiently large integers $N$,


$$
\sum_{r,s=-N}^{N}
 |\operatorname{Cum}(Y_1,Y_r,Y_s,Y_0)|\ge C N^{4d}.
 \tag{1}
$$


Thus (Q) fails for every such $d$, even at a fixed nonzero $h=1$, even if the double sum is restricted to strictly distinct times $0,1,r,s$. In particular violation is not due to lack of the eighth return moment, a large volatility coefficient, or repeated time indices.

The mechanism is that the square of a return at time 1 contains a positive monomial involving two common past innovations. It has a connected Gaussian pairing with the square at time 0 and the two later squares; each of the two links to the later squares carries the long-memory convolution. Nonnegativity of every other connected pairing prevents cancellation of these two simultaneously accumulating tails.

## 3. Existence, moments, and the known other two conditions

Use the classical Volterra expansion of Giraitis–Robinson–Surgailis (GRS), *A model for long memory conditional heteroscedasticity*, Annals of Applied Probability 10 (2000), 1002–1024, DOI [10.1214/aoap/1019487516](https://doi.org/10.1214/aoap/1019487516), Theorem 2.1, Eq. (2.1), and Section 3 (moments and diagrams):


$$
R_t=\sum_{m=0}^\infty P_{t,m},\qquad
 P_{t,m}=
  \sum_{j_1,\ldots,j_m\ge1}
    b_{j_1}\cdots b_{j_m}\,
    \epsilon_t\epsilon_{t-j_1}\cdots
    \epsilon_{t-j_1-\cdots-j_m}.
 \tag{2}
$$


The term $m=0$ is $\epsilon_t$. For any finite cutoff $K$, let $R^{[K]}_t$ denote the sum restricted to $0\le m\le K$ and each $1\le j_a\le K$. It is a finite polynomial with nonnegative monomial coefficients.

For fixed $m$, every summand is a product of distinct standard Gaussians (since the path times strictly decrease). Distinct paths determine distinct sets of times, because their order is uniquely the decreasing order. Different paths are orthogonal in $L^2$, and each product has $L^2$-norm one. Consequently the homogeneous Gaussian chaos of order $m+1$ in (2) is well defined in $L^2$, with $\|P_{t,m}\|_2^2=b^m$. The classical Gaussian hypercontractivity inequality (Nelson) for a homogeneous chaos of order $q$ states $\|V\|_p\le(p-1)^{q/2}\|V\|_2$ for $p\ge2$. Apply $p=8,q=m+1$ to obtain


$$
\|P_{t,m}\|_8\le 7^{(m+1)/2} b^{m/2}.
$$


The right sides sum because $7b<1$. This estimate applies first to finite truncations and their differences within a chaos; the square summability of omitted coefficients makes each fixed-order truncation converge in $L^8$. The uniform summable bound over $m$ then yields $R_t^{[K]}\to R_t$ in $L^8$. This also verifies existence of an eighth moment independently of how one chooses the moment theorem in GRS.

The limit is shift-covariant in the iid sequence, hence strictly stationary and causal. Each $R_t=\epsilon_t S_t$ with $S_t$ a function of prior innovations, and $\mathbb E(\epsilon_t\mid\epsilon_{u},u<t)=0$, so the returns are martingale differences and pairwise orthogonal in $L^2$. The series $\sum_j b_j R_{t-j}$ therefore converges in $L^2$. Multiplying by the independent $\epsilon_t$ preserves the $L^2$ norm of the difference from the limit. Expanding each $R_{t-j}$ using (2) and grouping according to the first step of its decreasing path recovers $R_t-\epsilon_t$ in $L^2$; convergence and grouping follow also from orthogonality of distinct paths and their square-summable coefficients. Thus the intended recurrence holds almost surely, simultaneously at countably many integer times after selecting versions. In particular $\sigma_t=1+\sum_j b_jR_{t-j}$ is past measurable, and the conditional variance of $R_t$ is $\sigma_t^2$. The shifted Gaussian sequence provides a strictly stationary fourth-order sequence $Y_t$.

For completeness, GRS Theorems 2.2–2.3, Assumptions 1–4 at printed pp1004–1006, apply with their $\theta=1-2d$, $a=1$, and power $l=2$. (Their $b^2$ corresponds to our $b$.) Their general (2.12) asks $11(\mathbb E\epsilon_0^4)^{1/2}b<1$; Remark 3.1 permits $7(\mathbb E\epsilon_0^4)^{1/2}b<1$ for Gaussian innovations. Both hold since $\mathbb E\epsilon_0^4=3$ and $b<1/100$. The covariance theorem gives


$$
\gamma_k:=\operatorname{Cov}(Y_0,Y_k)\sim C_0 k^{2d-1},
 \qquad C_0>0.
$$


The constant is strictly positive by their Corollary 2.1 and Theorem 2.2 (positive $a,c,\mathbb E R_0^2$). Their Theorem 2.3 gives the finite-dimensional partial-sum limits with the fractional Brownian exponent $H=1-\theta/2=1/2+d$. The earlier [Giraitis–Kokoszka–Leipus–Teyssière 2000, Theorems 2.2–2.3 p. 117](https://doi.org/10.1023/A:1009951213271) explicitly states the full functional convergence in D[0,1] under the same Gaussian smallness condition. For clarity we give a short tightness verification here. The covariance estimate implies


$$
\mathbb E\left|\sum_{j=1}^m Y_j\right|^2
 \le C_1m^{1+2d}
$$


for all $m\ge1$, by summing $m\gamma_0+2\sum_{k=1}^{m-1}(m-k)|\gamma_k|$ and using $\sum_{k\le m}k^{2d-1}=O(m^{2d})$. Stationarity gives the same bound for any contiguous integer block. Define $S_N(u)$ to be the continuous piecewise linear interpolation of $N^{-(1/2+d)}\sum_{j=1}^{k}Y_j$ at grid points $u=k/N$. For $v-u\ge 1/N$, write its increment as a block sum and at most two fractional endpoint increments; the triangle inequality in $L^2$ implies $\mathbb E|S_N(v)-S_N(u)|^2\le C_2(v-u)^{1+2d}$, since $N(v-u)+2\le3N(v-u)$. For shorter intervals there are at most two fractional increments and the same triangle inequality bounds the square by $C_3 N^{1-2d}(v-u)^2\le C_3(v-u)^{1+2d}$. Kolmogorov's criterion gives tightness in $C[0,1]$, because $1+2d>1$. The maximum difference from the step partial-sum process tends to zero in probability by the union bound:


$$
\mathbb P\!\left[
  N^{-(1/2+d)}\max_{1\le k\le N}|Y_k|>\eta
 \right]\le \eta^{-2}\mathbb E|Y_0|^2 N^{-2d}\longrightarrow0.
$$


Hence the same finite-dimensional limits yield the exact functional convergence in $D[0,1]$ required by the original. These established long-memory properties are not new claims, and the present violation concerns only the additional cumulant bound.

## 4. Nonnegative connected Gaussian diagrams

For real random variables $X_1,\ldots,X_4\in L^4$, define their joint fourth cumulant by


$$
\operatorname{Cum}(X_1,\ldots,X_4)=
 \sum_{\pi\in\mathcal P([4])}(-1)^{|\pi|-1}(|\pi|-1)!
 \prod_{B\in\pi}\mathbb E\prod_{a\in B}X_a.
 \tag{3}
$$


This standard formula shows multilinearity and, by Hölder's inequality and telescoping the products, joint continuity when each variable converges in $L^4$. It also shows (or use the centered fourth-moment formula) that addition of constants to any variable does not change it.

We use the connected-pairing form of the classical Gaussian product cumulant (Leonov–Shiryaev/Wick), with a direct proof. Suppose each $X_a$ is a monomial in a finite collection of independent standard Gaussian variables. Represent its factors as individually labelled vertices within group $a$, including repeated factors at the same innovation time. A Wick pairing joins factors having the same innovation time, giving contribution one; other pairings vanish. In the block moment for partition $\pi$ in (3), a pairing is allowed if each pair joins factors within the same block of $\pi$. For a pairing of all factors, join the four group labels whenever a pair connects their factors. Write $\tau$ for its connected-component partition of $[4]$. In (3), the coefficient for that pairing is


$$
\sum_{\pi\ge\tau}(-1)^{|\pi|-1}(|\pi|-1)!,
$$


which equals one if $\tau$ has one block and zero otherwise. For completeness, if $\tau$ has $j$ blocks this sum is $\sum_{k=1}^j S(j,k)(-1)^{k-1}(k-1)!$; the identity follows either from partition-lattice Möbius inversion or by taking the exponential generating function $\log(1+(e^x-1))=x$. Thus the joint cumulant is the number of pairings with equal-time factors that connect all four labelled groups. It is nonnegative. By multilinearity this remains true for any four polynomials in the Gaussians having nonnegative monomial coefficients. One may expand the polynomials as sums of separately indexed monomial terms; terms giving the same monomial are kept separately with their coefficients, and every selected term/diagram contributes faithfully to the cumulant without introducing cancellations.

Set $Z_t^{[K]}=(R_t^{[K]})^2$, a nonnegative-coefficient polynomial. Since $R_t^{[K]}\to R_t$ in $L^8$, 


$$
\|Z_t^{[K]}-R_t^2\|_4
 \le \|R_t^{[K]}-R_t\|_8\,\|R_t^{[K]}+R_t\|_8\to0.
$$


Consequently each cumulant of the truncated squares tends to the corresponding cumulant of the actual centered squares $Y_t$. This makes the following finite nonnegative diagram argument rigorous without exchanging a conditionally convergent infinite cumulant expansion.

## 5. Connected pairs give a two-tail lower bound

Fix positive integers $h,r,s$ with $r,s>h$, and let $i,j\ge1$. Use four labelled groups corresponding to $Z_0^{[K]},Z_h^{[K]},Z_r^{[K]},Z_s^{[K]}$. For $K$ sufficiently large in terms of these indices, the following ordered choices occur in the square of (2).

1. Group A, at time $0$: $\epsilon_0^2$, coefficient $1$, the square of the zeroth term.
2. Group B, at time $h$: $\epsilon_h^2\epsilon_0^2\epsilon_{-i}\epsilon_{-j}$, coefficient $b_h^2b_ib_j$, the product of the degree-three return monomials from paths $h\to 0\to-i$ and $h\to0\to-j$. We keep the paths ordered when expanding the square.
3. Group C, at time $r$: $\epsilon_r^2\epsilon_{-i}$, coefficient $2b_{r+i}$, the two cross products of the zeroth term and one-step path $r\to-i$.
4. Group D, at time $s$: $\epsilon_s^2\epsilon_{-j}$, coefficient $2b_{s+j}$, similarly.

There is a connected Wick pairing: pair each of the two $\epsilon_0$ factors in A with one of the two $\epsilon_0$ factors in B; pair B's two $\epsilon_h$'s within B; pair B's designated $\epsilon_{-i}$ with C's $\epsilon_{-i}$ and its designated $\epsilon_{-j}$ with D's $\epsilon_{-j}$; pair the two time-$r$ factors within C and the two time-$s$ factors within D. The induced graph contains A–B, B–C and B–D, hence is connected. Even when $i=j$, factor labels make the pairing legitimate. Every pair connects equal innovation times, so it contributes one. The total weighted contribution of this one type of pairing is at least $4b_h^2b_ib_jb_{r+i}b_{s+j}$ for the ordered choices. Distinct ordered $i,j$ give distinct terms in the deliberately uncollected square expansion of group B, or distinct group C/D choices. Cross-term multiplicities 2 in C and D are genuine separate square terms. There is no double counting of a fixed term/diagram; even if some monomial values coincide, their coefficients add under polynomial multilinearity.

All other contributions to the cumulant are nonnegative by Section 4. Fix $M$, sum the selected contributions for $1\le i,j\le M$ and take $K$ large enough for all these finitely many paths. Let $K\to\infty$ using $L^4$ continuity, and then $M\to\infty$, using nonnegativity. We find that


$$
\operatorname{Cum}(Y_0,Y_h,Y_r,Y_s)
 \ge 4b_h^2 B(r)B(s),\qquad
 B(u)=\sum_{i\ge1} b_i b_{u+i}.
 \tag{4}
$$


The convolution is finite by Cauchy–Schwarz. This argument uses a fixed positive $h$; in particular $h=1$ is sufficient and avoids relying on the permissibility of $h=0$.

For $u\ge1$, take just indices $u\le i\le2u$ in $B(u)$. Since $d-1<0$, their contributions obey


$$
B(u)\ge u\,c^2(2u)^{d-1}(3u)^{d-1}
       = c^2 2^{d-1}3^{d-1}u^{2d-1}.
 \tag{5}
$$


For $N$ large, choose $r$ from $[\lceil N/2\rceil,\lfloor3N/4\rfloor]$ and $s$ from $[\lfloor3N/4\rfloor+1,N]$. These sets contain at least a constant multiple of $N$ integers each, satisfy $r,s>1$, and $r\ne s$. In this range (5) gives $B(r),B(s)\ge C_4N^{2d-1}$ and hence (4) gives


$$
\sum_{r,s=-N}^N|\operatorname{Cum}(Y_1,Y_r,Y_s,Y_0)|
 \ge C_5 N^2 (N^{2d-1})^2 = C_5N^{4d}.
$$


Here $C_5>0$ is independent of $N$, because $b_1=c>0$. As $N^{4d}/N^{2d}=N^{2d}\to\infty$, the conjectured bound fails. This establishes the full negative answer in every original memory-exponent range permitted, with arbitrarily small squared weight norm and finite moments as required.

## Relation to earlier work

The Volterra solution and diagram expansion are established in [Giraitis–Robinson–Surgailis (2000)](https://doi.org/10.1214/aoap/1019487516), Theorems 2.1–2.3, equation (2.1), Section 3, and Remark 3.1; the covariance and functional limits are known, including [Giraitis–Kokoszka–Leipus–Teyssière (2000)](https://doi.org/10.1023/A:1009951213271), Theorems 2.2–2.3. The connected-pairing expansion is classical [Leonov–Shiryaev (1959)](https://doi.org/10.1137/1104031), and the Gaussian hypercontractivity inequality is classical [Nelson (1973)](https://doi.org/10.1016/0022-1236(73)90025-6). The new result is the particular connected pairing lower bound with two separately summed long-memory lags.

The 2005 [corrigendum](https://doi.org/10.1016/j.jeconom.2004.08.001) of the 2003 paper corrects steps in the covariance-estimator argument on p. 291, not the LARCH conjecture on p. 278. The 2006 exact reprise cites the earlier limit theory [Berkes–Horváth (2003)](https://doi.org/10.1214/aoap/1050689598) and [Giraitis–Leipus–Robinson–Surgailis (2004)](https://doi.org/10.1093/jjfinec/nbh008) but leaves the cumulant bound unresolved. [Berkes–Horváth–Kokoszka–Shao (2005)](https://www.stat.colostate.edu/~piotr/q8.pdf#page=3), condition (1.14), assumes a similar inequality in proving a Bartlett-estimator theorem. No failure of these conditional theorems under their stated hypotheses is asserted, and no matching upper exponent is claimed.

The 2001 published text was inspected in indexed form; the 2003 published author-hosted PDF and 2006 arXiv version were directly inspected. The 1999–2000 precursor of the rescaled-variance work is cited in the literature but its exact conjecture text was not recovered. The full journal version of Berkes–Horváth (2003) and the 2012 book by Giraitis–Koul–Surgailis were not exhaustively available in the priority search. The explicit later reprise provides direct evidence of source scope. No absolute priority assertion is made.

## AI Usage

OpenAI Dot identified the conjecture, constructed the connected-pairing counterexample and prepared this note.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the original formulation, the mathematical proof and the scoped priority evidence, including the earlier fractional Brownian functional limit.
