# First-hitting tail for a critical Cauchy walk

## Proof

Let \(\xi=X+1\), a nonnegative integer offspring variable of mean one and nondegenerate heavy tail. The queue exploration of the associated BGW begins with one unprocessed individual and changes by X at each visit. The first empty time is its total progeny, hence has law ζ. The critical nondegenerate BGW becomes extinct a.s. (strict convexity of pgf with G'(1)=1 gives no fixed point below one). Write
\[
 G(z)=\mathbb E z^\xi,\quad F(s)=\mathbb E s^\zeta,\quad F(s)=s G(F(s)),\quad 0<s<1.
\]
The offspring tail is P(ξ>x)~L(x)/x as x→∞, including real x by monotonicity and uniform variation under bounded shifts. Extend L positively to the real line with standard slowly varying interpolation if necessary.

### 1. Critical offspring-transform asymptotics

Set
\[
 \ell(x)=\int_x^\infty \frac{L(v)}v\,dv .
\]
This integral is finite by E ξ=1 and tail comparison. It is slowly varying, tends to zero, and L(x)/ell(x)→0. Indeed for any M>1, the integral on [x,Mx] is asymptotic to L(x) log M by the uniform convergence theorem. Taking M arbitrarily large implies ell(x)/L(x)→∞, and for fixed M the difference ell(x)−ell(Mx) is then o(ell(x)), proving slow variation (also for M<1).

The truncated factorial second moment satisfies
\[
 B_\xi(x):=\mathbb E[\xi(\xi-1)1_{\xi\le x}]\sim x L(x).
\]
To see this, integrate the tail:
\[
 \mathbb E[\xi^2 1_{\xi\le x}]
 =2\int_0^x t P(\xi>t)\,dt-x^2P(\xi>x)
 \sim 2xL(x)-xL(x)=xL(x).
\]
Karamata gives the integral asymptotic since L slowly varying, and subtracting the first moment is negligible because xL(x)→∞.

For w↓0, Karamata's Laplace–Stieltjes theorem with index 1 gives
\[
 \int e^{-w y}\,dB_\xi(y)\sim \Gamma(2)w^{-1}L(1/w)=w^{-1}L(1/w).
\]
Using w=−log(1−u)~u,
\[
 G''(1-u)=(1-u)^{-2}\int e^{-wy}\,dB_\xi(y)\sim \frac{L(1/u)}u.
\]
Integration from 0 to u, using G'(1)=1 and a uniform multiplicative error for all sufficiently small v, yields
\[
 1-G'(1-u)=\int_0^u G''(1-v)\,dv\sim\ell(1/u).
\]
Another integration and Karamata (index zero) give
\[
 G(1-u)-(1-u)
 =\int_0^u [1-G'(1-v)]\,dv
 \sim u\ell(1/u).
\]
All asymptotics use only the integrated tail and not individual point masses.

### 2. Identify the original scale

Let h_n=|b_n|. Since a_n→∞ and X≥−1, eventually b_n=−nE[X1_{X>a_n}]. Tail integration and L/ell→0 give
\[
 \mathbb E[X1_{X>a_n}]\sim\ell(a_n),\quad
 a_n\sim nL(a_n),\quad h_n\sim n\ell(a_n),\quad h_n/a_n\to\infty .
\]
(The exact first tail integral has an additional a_n P(X>a_n)~L(a_n), negligible. ≥ vs > asymptotically identical here.)

We also have ell(h_n)~ell(a_n). For any δ∈(0,1), Potter gives, eventually,
\[
 0\le \ell(a_n)-\ell(h_n)
 \le C L(a_n)\int_1^{h_n/a_n}t^{\delta-1}\,dt
 \le C' L(a_n)(h_n/a_n)^\delta .
\]
Dividing by ell(a_n), using h_n/a_n~ell(a_n)/L(a_n), bounds the ratio by a constant times (ell(a_n)/L(a_n))^{δ−1}→0. In particular
\[
 h_n/\ell(h_n)\sim n .
\]
The map R(x)=x/ell(x) is increasing and regularly varying with index 1 and has a positive regularly varying asymptotic inverse of index 1. Hence h_n is regularly varying of index 1 (as sequence), and h_n~R^{-1}(n). This argument does not require the initially chosen a_n to be monotone.

Put u(s)=1−F(s), x(s)=1/u(s), t=1−s. Since ζ finite a.s., u↓0. The defining implicit equation and the just-derived pgf expansion imply
\[
 (1-s)G(F(s))=G(F(s))-F(s)\sim u\ell(1/u),\quad
 t\sim\ell(x)/x.
\]
Thus R(x(s))~1/t, and inversion gives x(s)~h_{\lfloor1/t\rfloor}. This precisely matches the original centering sequence.

### 3. Second derivative: the extra endpoint information

Denote
\[
 D(s)=1-sG'(F(s)).
\]
It is positive for s<1 (G'(F)≤1), and D=(1-s)+s(1-G'(F))~ell(x) since t~ell(x)/x. Implicit differentiation, legitimate on 0<s<1, gives
\[
 F'(s)=G(F(s))/D(s)\sim1/\ell(x),
\]
\[
 F''(s)=\bigl(2G'(F(s)) F'(s)+s G''(F(s))F'(s)^2\bigr)/D(s)
 \sim \frac{x L(x)}{\ell(x)^3}.
\]
Indeed the ratio of the second numerator term to the first is asymptotic to xL(x)/(2ell(x))→∞, since L/ell is positive slowly varying. The t relation from step 2 therefore gives
\[
 F''(s)\sim (1-s)^{-1} D_0(1/(1-s)),\qquad
 D_0(n)=\frac{L(h_{\lfloor n\rfloor})}{\ell(h_{\lfloor n\rfloor})^2}.
\]
The function D_0 is slowly varying by composition with h_n regularly varying of positive index. The formulas use only regular variation under argument ratio→1. They do not differentiate any unproven asymptotic equivalence.

### 4. Recover exact hitting-time tail

Let p_m=P(ζ=m) and B(y)=Σ_{m≤y} m(m−1)p_m. The Laplace transform of dB is \(e^{-2w}F''(e^{-w})\), hence is asymptotic to \(w^{-1}D_0(1/w)\) as w↓0. Since all coefficients are nonnegative, the Tauberian direction of Karamata's Laplace–Stieltjes theorem at index 1 implies
\[
 B(y)\sim yD_0(y).
\]
For n→∞, replace 1/[m(m−1)] by m^{-2} with a multiplicative factor 1+O(1/n) uniformly m≥n. Then partial integration over [n,∞) gives
\[
\begin{aligned}
 P(\zeta\ge n)
 &\sim\int_{[n,\infty)}y^{-2}\,dB(y)\\
 &=-n^{-2}B(n-)+2\int_n^\infty y^{-3}B(y)\,dy\\
 &\sim \frac{D_0(n)}n .
\end{aligned}
\]
To justify the last line without risking cancellation: the first term divided by D_0(n)/n tends to −1 (B(n−1)~nD_0(n)), the second tends to 2 by Karamata's integral tail theorem for y^{-2}D_0(y); boundary at infinity zero. Therefore total ratio→1. The proof covers sparse lattice support as no individual coefficient estimates were used.

Finally,
\[
 \boxed{P(\zeta\ge n)\sim \frac{L(h_n)}{n\ell(h_n)^2}
 \sim \frac{n L(|b_n|)}{b_n^2}.}
\]
This proves the whole exercise.

## Context and optional corollaries

KR2018/2019 Prop12(i) now has Λ(n)~n/h_n~1/ell(h_n)~1/ell(a_n) under the original tail-only hypothesis. Their Cor14(iii) then directly gives P(T_1>n)~ell(h_n)~ell(a_n) for the first weak ascending ladder time. This is an optional consequence with their prior fluctuation theorem explicitly credited, not a second counted original question. Alternatively use F(s) and their identity for the ladder-time transform.

For an explicit tail-only law outside the local assumption, take P(X=2j)=c/[j² log²(j+1)] for j≥1, P(X=−1)=Σ_{j≥1}2jP(X=2j), and put remaining mass at zero. Choose c>0 sufficiently small. Then E X=0 and P(X≥n)~2c/(n log²n), but P(X=j)=0 on every positive odd integer. The theorem applies and gives P(ζ≥n)~1/(2cn), whereas the local pmf hypothesis of KR Lemma17 is plainly absent. One can omit mass at 0 by appropriate c to obtain periodic total progeny; our cumulative proof is unaffected. No claim for universal point probability asymptotics under tail-only assumption.

The shorter alternative relying on KR Prop12 and the first-order pgf relation would identify Λ through their already proved exact analytic representation; the second-derivative proof is self-contained relative to classical Karamata and avoids their advanced random-walk theorem entirely. Since the explicit question was posed after KR and the 2025 endpoint discussion does not settle it, the full-tail answer is conservatively an original question candidate, not an absolute first-proof claim.

