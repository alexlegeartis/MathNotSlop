# Sharp convergence rates for a boundary-modified Zipf birth–death truncation (2009)

Alexey Kravatskiy

## Abstract
For the Zipf birth–death chain with rates $\lambda_0=1$ and $\lambda_j=\mu_j=(j+1)^4$ for $j\ge1$, ordinary killed truncation at size $k$ has an error of order $k^{-1}$ at every fixed positive time and fixed transition entry. The two boundary modifications proposed by Klar, Parthasarathy and Henze have errors of order at most $k^{-2}$ and $k^{-3}$, respectively, with both orders attained for the return probability at zero. More generally, for an exponent $s>2$, multiplying the terminal death rate by $(k-1)^a$ and dividing the terminal birth rate by the same factor gives error $O(k^{1-s}+k^{-2a})$ for $a=1,2$. A reflected comparison chain separates omitted holding mass from killing at the terminal state.

## Problem
Klar, Parthasarathy and Henze ([2009/2010, §6.1, pp. 138–139](https://publikationen.bibliothek.kit.edu/1000020079/171093616#page=11)) asked for a theoretical explanation of the faster convergence of two boundary modifications for a Zipf birth–death model with exponent 4. We give an exact mathematical explanation for their displayed model and an extension to fixed exponents $s>2$, without making claims about unspecified finite-precision behavior.

## Result

Let $s>1$. Let $X$ be the continuous-time birth–death chain on $\mathbb N_0=\{0,1,\dots\}$ with $\mu_0=0,\lambda_0=1$ and $\lambda_j=\mu_j=(j+1)^s$ for $j\ge1$. Write $P_{mr}(t)=\Pr_m(X_t=r)$, with $X_0=m$. Put $B=k-1$, $N=k-2$. For $a=0,1,2$, let $Y^{(a,k)}$ be the chain on $\{0,\dots,B\}$ with an absorbing cemetery state $\dagger$: below $B$ keep the original rates, and at $B$ jump to $N$ at rate $\mu'_B=(k-1)^a k^s$, or to $\dagger$ at rate $\lambda'_B=k^s/(k-1)^a$. Write $P^{(a,k)}_{mr}(t)=\Pr_m(Y_t^{(a,k)}=r)$, not conditioned on survival. These are precisely the substochastic matrix exponential / finite continued-fraction approximants in §6.1–6.2 of Klar, Parthasarathy and Henze's article. The case $a=0$ kills the original chain at its first visit to $k$.

**Theorem.** For every fixed $s>1$, $m,r\in\mathbb N_0$, $T>0$, and all sufficiently large integers $k$,


$$
0\le P_{mr}(t)-P^{(0,k)}_{mr}(t)\le (m+T)/k,\quad 0\le t\le T,
$$


and, for each $a=1,2$,


$$
\sup_{0\le t\le T}|P^{(a,k)}_{mr}(t)-P_{mr}(t)|
 \le C_{m,r,s,T}\big(k^{1-s}+k^{-2a}\big).
$$


If $s>2$, for each fixed $t>0$ the ordinary truncation error is $\Theta(k^{-1})$ for every fixed $m,r$. Here $\Theta(k^{-b})$ means positive upper and lower constant multiples of $k^{-b}$ for all sufficiently large $k$. For the return probability $m=r=0$, a stronger signed conclusion is available: the modified error is


$$
P^{(a,k)}_{00}(t)-P_{00}(t)=
 \begin{cases}
 -\Theta(k^{-2a}), & 2a<s-1,\\
 +\Theta(k^{1-s}), & 2a>s-1,
 \end{cases}
 \quad s>2,\quad a=1,2.
$$


At equality $2a=s-1$ the upper bound holds; cancellation is not excluded. In particular at the source's $s=4$, the original approximation underestimates by $\Theta(k^{-1})$, modification 1 underestimates by $\Theta(k^{-2})$, and modification 2 overestimates by $\Theta(k^{-3})$. Both modifications give strictly higher-order accuracy at every fixed positive time, for all fixed entries; only the displayed return entry is claimed to attain the two improved orders. The exact exponential and continued fraction give the same numbers at a given order.

## Proof: Reversible weights and a shared reflected core

The jump chain of $X$ is the reflected symmetric nearest-neighbor walk: at every positive integer it chooses up or down with equal probability, while at zero it jumps to one. It returns to zero infinitely often almost surely by the classical gambler's-ruin probabilities. The independent holding times upon visits to zero are exponential with mean one; their infinite sum is infinite almost surely. Hence $X$ cannot explode, despite unbounded jump rates.

The positive weights $w_j=(j+1)^{-s}$ satisfy $w_j\lambda_j=w_{j+1}\mu_{j+1}=1$, including the edge from zero. Path reversal (first on a finite sequence of jumps and then by nonexplosion) gives $w_i P_{ij}(t)=w_jP_{ji}(t)$. These summable weights have total $\zeta(s)$, so normalized they give the invariant probability. In particular,


$$
P_{mj}(u)\le w_j/w_m. \tag{1}
$$


For $Y^{(a,k)}$ on the noncemetery states, define $w'_j=w_j$ for $j<B$, and $w'_B=k^{-s}(k-1)^{-a}$. Then every remaining internal edge has conductance one: $w'_j\lambda'_j=w'_{j+1}\mu'_{j+1}=1$, where unchanged interior rates are understood. The killed transition matrix on noncemetery states satisfies detailed balance with these weights by the same path reversal with no cemetery jump. Thus $P^{(a,k)}_{mj}(u)\le w'_j/w_m$ for $m<B$, and specifically


$$
w'_B\lambda'_B=(k-1)^{-2a}. \tag{2}
$$



Let $R$ be the genuine reflected chain on $\{0,\dots,N\}$: suppress the upward jump from $N$ and leave all other rates unchanged. Denote its transition probabilities by $R_{jr}(v)$. For fixed $r$ and $k>r+2$, put $f(v,j)=R_{jr}(v)$ on this core and extend it constantly to all $j>N$ with value $f(v,N)$; put $f(v,\dagger)=0$. Since the core is finite, $\partial_v f=L_R f$ there. Moreover


$$
|\partial_v f(v,j)|\le C_r,\qquad 0\le f(v,j)\le1, \tag{3}
$$


for a constant independent of $k$ and $v$, by the identity $\partial_v f=R(v)L_R \mathbf 1_{\{r\}}$ and supremum-norm contraction of a Markov semigroup. The generator applied to the indicator is supported at $r$ and its immediate neighbors, whose rates are unchanged for all sufficiently large $k$.

For fixed $t$, the function $(u,j)\mapsto f(t-u,j)$ is a bounded time-dependent test function. On $0,\dots,N$, its generator under $X$ equals $L_R f$: the suppressed upward jump at $N$ produces zero since the extension is constant. At $j>N$ its generator under $X$ is zero since both neighbors have the plateau value (including the boundary with $N$). Thus its combined time derivative and generator vanish on the core and equal $-\partial_v f(t-u,N)$ above it. This combined expression is uniformly bounded by (3). Dynkin's formula applies, for example by first stopping on leaving finite sets and taking the limit using nonexplosion and boundedness of the test function and of the combined expression. At time $t$, $f(0,j)=\mathbf 1_{\{j=r\}}$ because $r<N$. Consequently


$$
R_{mr}(t)-P_{mr}(t)
=\int_0^t\Pr_m(X_u>N)\,\partial_v f(t-u,N)\,du. \tag{4}
$$


For the finite killed modified chain, the same computation holds except at $B$: the jump to $N$ leaves the test function unchanged, but jumping to cemetery subtracts $\lambda'_B f(t-u,N)$. Therefore


$$
R_{mr}(t)-P^{(a,k)}_{mr}(t)
=\int_0^t P^{(a,k)}_{mB}(u)
 \big(\partial_v f(t-u,N)+\lambda'_B f(t-u,N)\big)\,du. \tag{5}
$$


The two identities isolate two genuinely different effects. Rare excursions into the discarded tail consume time. The modified finite boundary retains very little holding mass but can kill. From (1)–(5),


$$
|R_{mr}(t)-P_{mr}(t)|\le T C_r w_m^{-1}\sum_{j>N}w_j,
$$




$$
|R_{mr}(t)-P^{(a,k)}_{mr}(t)|\le T w_m^{-1}\big(C_r w'_B+(k-1)^{-2a}\big).
$$


The sum is $\Theta(k^{1-s})$ by the integral test. Since $w'_B=O(k^{-s-a})$, the triangle inequality proves the asserted modified upper bounds for every $s>1$.

## Proof: A quantitative entrance estimate for $s>2$

We give the needed elementary excursion fact. Fix integers $b\ge0,\ i>b$. For the symmetric jump walk killed on hitting $b$, the expected number of visits to $j>b$, starting from $i$, is $2\min(i-b,j-b)$. Indeed the chance of hitting $j$ before $b$ is $(i-b)/(j-b)$ if $i<j$, and one if $i\ge j$. On each visit to $j$ the next excursion hits $b$ before returning to $j$ with probability $1/[2(j-b)]$: it must first step down and then win gambler's ruin on $\{b,\dots,j\}$. Summing the resulting geometric number of visits proves the formula. Its continuous-time occupation is obtained by multiplying by the holding mean $w_j/2$. In particular


$$
\sup_{i>b} \mathbb E_i \tau_b
\le M_b:=\sum_{j>b}(j-b)w_j. \tag{6}
$$


For $s>2$, $M_b<\infty$ and $M_b\to0$, by dominance by the tail of $\sum_j(j+1)^{1-s}$.

For a reflected finite interval $\{b,\dots,L\}$ with $b$ absorbing, conductances one on each edge, positive weights $\widetilde w_j$, interior rates $1/\widetilde w_j$ in both directions and only a downward jump at $L$, the expected continuous occupation at $j>b$ is likewise


$$
\mathbb E_i\int_0^{\tau_b}\mathbf 1_{\{Z_u=j\}}du
=\min(i-b,j-b)\widetilde w_j . \tag{7}
$$


The visit formula for $j<L$ is unchanged because upward excursions hit $j$ again before they can hit $b$; at the reflecting top $L$ itself, the escape probability on a visit is $1/(L-b)$ (no factor $1/2$) and the holding mean is $\widetilde w_L$ (no factor $1/2$). This gives the same product and proves (7) even at the boundary. All these chains have conductance one on each internal edge. For the reflecting version of $Y^{(a,k)}$ obtained by suppressing killing, its weights $w'_j\le w_j$, so the analogous mean descent bound is again $M_b$.

Fix $0<\delta<T$ and terminal state $r$. Choose $b>r$ large enough for $M_b<\delta/16$. Markov's inequality shows that for all large $k$, for any initial state $i>b$ in the infinite chain or either reflected chain, the probability of reaching $b$ by time $\delta/4$ is at least $3/4$. From $b$ choose a finite deterministic downward path to $r$, requiring all its holding times together to be at most $\delta/4$. This has probability bounded below by a strictly positive constant depending on $b,r,\delta$ but not on $k$, since all relevant rates are unchanged. Once at $r$, hold there through the desired instant in $[\delta,T]$; this contributes a factor at least $e^{-q_rT}>0$, where $q_r=\lambda_r+\mu_r$. In the infinite and reflected chains there is consequently a uniform positive lower bound for their transition probability from every admissible $i>b$ to $r$ at every $u\in[\delta,T]$.

For the killed modified chain started at $B$, couple it with its reflecting version by an independent exponential killing clock run at rate $\lambda'_B$ only during occupation of state $B$. Using (7), the probability of killing before it first reaches $b$ is at most $\lambda'_B(B-b)w'_B=(B-b)/(k-1)^{2a}\to0$, because $1-e^{-x}\le x$. For large $k$, this loss is less than $1/4$, leaving probability at least $1/2$ of reaching $b$ within time $\delta/4$ and unkilled. The same fixed lower path and holding event avoids $B$. We have proved the following uniform bounds needed below: for $s>2$, fixed $0<\delta<T$, and sufficiently large $k$, all three expressions


$$
\inf_{j>N,\,u\in[\delta,T]}P_{j0}(u),\qquad
\inf_{u\in[\delta,T]}R_{N0}(u),\qquad
\inf_{u\in[\delta,T]}P^{(a,k)}_{B0}(u)
\tag{8}
$$


have a common strictly positive lower bound $c$, independent of $k$. The last assertion uses $a=1,2$.

## Proof: Sharp signed error at zero

For $r=0$, the function $v\mapsto f(v,N)$ in (4)–(5) is nondecreasing. To see this, the finite nearest-neighbor reflected chain is stochastically monotone by the usual coalescing coupling: start two independent chains from ordered states and run independently until they meet, then run them together. Nearest-neighbor jumps and absence of simultaneous independent jump times imply they cannot cross before meeting. In particular $R_{j0}(v)\ge R_{N0}(v)$ for $j\le N$, because the event of being zero is decreasing in state. The semigroup identity yields $R_{N0}(v+h)=\sum_j R_{Nj}(h)R_{j0}(v)\ge R_{N0}(v)$. Differentiability then gives $\partial_v f(v,N)\ge0$, and $f(0,N)=0$ when $N>0$.

Fix $t>0$ and use (8) with $\delta=t/3,T=t$. Reversibility gives, for $u\in[\delta,t]$,


$$
\Pr_0(X_u>N)=\sum_{j>N} w_jP_{j0}(u)\ge c\sum_{j>N}w_j.
$$


In (4), the integral over this interval is bounded below by $c\sum_{j>N}w_j[f(t-\delta,N)-f(0,N)]$, which is at least $c'\sum_{j>N}w_j$ by (8). Combining with the upper bound proves


$$
R_{00}(t)-P_{00}(t)=\Theta(k^{1-s}). \tag{9}
$$


Similarly, in the killed modified chain $P^{(a,k)}_{0B}(u)=w'_B P^{(a,k)}_{B0}(u)\ge c w'_B$ for $u\in[\delta,2\delta]$. On this interval $t-u\in[\delta,2\delta]$ so $f(t-u,N)\ge c$. The nonnegative integrand in (5) then shows


$$
R_{00}(t)-P^{(a,k)}_{00}(t)\ge c^2\delta\,w'_B\lambda'_B.
$$


The previous upper bound is $O(w'_B+(k-1)^{-2a})$. Since $s>2$ and $a=1,2$, $s>a$, this is $O(k^{-2a})$. Hence


$$
R_{00}(t)-P^{(a,k)}_{00}(t)=\Theta(k^{-2a}). \tag{10}
$$


Subtracting these two positive quantities gives the signed conclusions and the two precise orders for $s=4$. The equal-exponent case need not have this sign argument.

## Proof: Sharp ordinary killed error

For $a=0$, $P^{(0,k)}_{mr}(t)=\Pr_m(X_t=r,\tau_k>t)$, by equality up to the first jump into state $k$. For $m<k$, the chance of hitting $k$ before the next visit to zero is $m/k$ (zero when $m=0$, treating the initial excursion separately only if $m>0$). Each subsequent departure from zero by time $t$ starts an excursion with chance $1/k$ of ever hitting $k$. The expected number of departures from zero up to $t$ equals $\int_0^t\Pr_m(X_u=0)\lambda_0du\le t$, by the transition intensity or direct compensation. Strong Markov at each departure and a union bound, using the eventual success event rather than requiring it to finish by $t$, give $\Pr_m(\tau_k\le t)\le(m+t)/k$. This proves the claimed upper bound.

For the matching lower bound when $s>2$, let $t>0$, fix $m,r$, and choose an integer $b>\max(m,r)$ so large that $2M_b<t/4$. The finite path of upward jumps from $m$ to $b+1$ can be required to complete within time $t/4$, with positive fixed probability. Starting at $i=b+1$, the probability of hitting $k$ before $b$ is $1/(k-b)$. Condition on this success. For the symmetric nearest-neighbor walk killed at $b,k$, the unconditioned Green function at $j\in(b,k)$ is


$$
G(i,j)=2\frac{(\min(i,j)-b)(k-\max(i,j))}{k-b}.
$$


It follows from solving the piecewise-linear difference equation with zero endpoint values and derivative jump $-2$ at $i$, or by gambler's ruin. The probability of success from state $j$ is $h(j)=(j-b)/(k-b)$; the conditioned Green function is $G(i,j)h(j)/h(i)$, by the Markov property applied at each visit to $j$. This is at most $2(j-b)$: for $j\ge i$ it simplifies to $2(j-b)(k-j)/(k-b)$, and for $j<i$ use $(j-b)/(i-b)\le1$. Holding times retain their independent original exponential laws under conditioning on the jump-chain success event. Thus the mean time to reach $k$ conditional on success is at most $M_b$. From $k$, the expected further time to reach $b$ is also at most $M_b$ by (6). By the strong Markov property the mean sum, conditional on the successful climb, is at most $2M_b<t/4$. Markov's inequality gives conditional probability at least $1/2$ that both parts together take at most $t/2$. Upon return to $b$, take a fixed downward path to $r$ in at most $t/4$, and then hold at $r$ until time $t$. This final path event has uniform positive probability for any available remaining duration at least $t/4$ and at most $t$. The whole constructed event is contained in $\{\tau_k\le t,\ X_t=r\}$ and has probability at least a constant times $1/(k-b)$. This yields the matching lower bound.

## Exact correspondence of the two numerical schemes

Write $A$ for the finite row generator on $0,\dots,k-1$ with the cemetery removed. Its last diagonal is $-(\lambda'_B+\mu'_B)$, last downward entry $\mu'_B$, and its finite internal off-diagonals and other diagonals are unchanged. It is the transpose, under the column-vector convention, of the source's matrix $Q$ in §6.2. Its substochastic transition matrix is $e^{tA}$. The Laplace transform for real $z>0$ is


$$
\int_0^\infty e^{-zt}e^{tA}\,dt=(zI-A)^{-1}.
$$


Taking the $00$ entry by Schur complementation down this tridiagonal matrix gives exactly the finite continued fraction in §5 with terminal denominator $z+\mu'_B+\lambda'_B$, and Cramer's rule gives the determinant ratio $A_{k-1}(z)/B_k(z)$ in source Eqs. (2)–(3). Here $A_{k-1}$ and $B_k$ are the source's minor and full determinant, not the row generator $A$. Since detailed-balance weights symmetrize the finite subgenerator and all internal off-diagonals are nonzero, its eigenvalues are real and simple: an eigenvector is uniquely determined by its first coordinate via the tridiagonal recurrence. The inverse Laplace transform is the finite spectral sum in Eq. (4), equal to the exact $00$ matrix-exponential entry. More generally the finite resolvent determines every entry uniquely. Thus the two schemes compute the same mathematical approximant when the same rates and order are used consistently.

The signed error estimates establish the acceleration in exact arithmetic. It also shows why the published numerical differences between Tables 1 and 2 at the same $k$ and modified rates cannot be explained by distinct mathematical limits of those formulas: at $k=20,t=0.5,a=2$, the source reports $0.9241167$ and $0.9241519$, a difference well beyond rounding the same exact number to seven decimals. We do not diagnose which numerical calculation produced the discrepancy. Nor is the stationary value $1/\zeta(s)$ equal to the true finite-time return probability. By reversibility with stationary law $\bar w=w/\zeta(s)$, writing $g=\mathbf1_{\{0\}}-\bar w_0$, 


$$
P_{00}(t)-\bar w_0=\|P_{t/2}g\|^2_{L^2(\bar w)}/\bar w_0>0
$$


for every finite $t>0$, since the self-adjoint strongly continuous semigroup has injective positive-time operators (spectral theorem) and $g\ne0$. Numerical near-equality at large times is possible. The theorem concerns exact transient probabilities, which is the mathematical problem behind §6.1.


## Earlier work

Klar et al. already derive finite CF approximations and their classical error expansions with their explicit reference to Murphy–O'Donohoe 1975, *Some properties of continued fractions with applications in Markov processes*, IMA J. Appl. Math. 16, 57–71. The finite generator and the two modifications are their own. The classical gambler's ruin and finite Green formulas, reversibility, and CF resolvent algebra were known; none is claimed new. The source §6.2 itself introduces genuine reflection by deleting the top birth, gives numerical improvement and recognizes the two methods; our proof uses reflection one state lower as a shared comparison, and identifies delay/mass and killing as separate quantitative error mechanisms.

Crawford–Stutz–Lange, *Coupling bounds for approximating birth–death processes by truncation*, Statistics & Probability Letters 109 (2016), 30–38, [DOI 10.1016/j.spl.2015.10.013](https://doi.org/10.1016/j.spl.2015.10.013). Their [direct §3](https://pmc.ncbi.nlm.nih.gov/articles/PMC4662656/#sec3) gives a general coupling and hitting bounds between original and reflected chain, and §1 cites Klar et al. for heavy power-law stationary tails. These broad hitting bounds do not give the present tail-occupation vs modified-killing separation or the sharp comparative orders for the specific unbounded-rate Zipf chain. Crawford–Suchard 2012, [DOI 10.1007/s00285-011-0471-z](https://doi.org/10.1007/s00285-011-0471-z), and Crawford et al. 2014 give computational inversion and CF convergence methods, distinct from these exact boundary-rate orders. Stationary truncation surveys and stationary error bounds concern stationary distributions, not these fixed-time substochastic kernels. Same-author related Ebner–Henze–Parthasarathy 2013, *Ramanujan theta functions and birth and death processes*, [DOI 10.1016/j.spl.2013.08.005](https://doi.org/10.1016/j.spl.2013.08.005), uses distinct theta-function and bounded geometric-rate chains; detailed primary publisher section snippets were accessed, full binary inaccessible, so the exact full-text priority caveat remains. Its abstract and indexed numerical section do not assert these Zipf boundary-error orders. No claim of absolute firstness.


## AI Usage
OpenAI Dot developed the proof and prepared the exposition.

## AI Reviewers
A different OpenAI Dot research agent independently checked the original statement, complete mathematical proof and scoped priority.
