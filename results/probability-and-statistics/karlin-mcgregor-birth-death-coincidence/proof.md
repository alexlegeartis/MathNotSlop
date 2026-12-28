# Coincidence probability and finite-mean criterion for birth–death processes (1959)

Let the continuous-time birth–death process have positive finite rates \(\lambda_r\) for births, \(\mu_r\) for deaths (\(r\ge1\)), and \(\mu_0=0\). Put \(\pi_0=1\), \(\pi_r=(\lambda_0\cdots\lambda_{r-1})/(\mu_1\cdots\mu_r)\), and \(c_r=\lambda_r\pi_r\). The source assumes \(\sum_r(\pi_r+c_r^{-1})=\infty\), ensuring uniqueness of the process from its rates. The first meeting of two independent particles in a finite state is \(T\), with \(T=\infty\) if it never takes place.

## Finite expectation

**Criterion:** for every pair of distinct finite starts, \(\mathbb E T<\infty\) if and only if \(\sum_r\pi_r<\infty\).

Every ordered distinct starting pair reaches \((0,1)\) with positive probability along a finite pre-meeting product path. Thus finite mean anywhere implies finite mean starting from \((0,1)\). A nonconservative process has positive probability of an upper particle exploding before it hits zero while the lower particle holds at zero; this case, already treated by the source, has infinite expected coincidence time.

For a conservative process couple the two copies by keeping their independent paths until first meeting and making their futures agree thereafter. The classical coupling inequality, applied to the original independent first coincidence time, gives
\[
 \|P_t(1,\cdot)-P_t(0,\cdot)\|_1\le 2\mathbb P_{0,1}(T>t).
\]
Since zero has only one outgoing edge, the backward equation gives
\(\partial_t P_t(0,k)=\lambda_0(P_t(1,k)-P_t(0,k))\). Integrate coordinatewise and sum absolute values to obtain
\[
 \|P_v(0,\cdot)-P_u(0,\cdot)\|_1\le
 2\lambda_0\int_u^v\mathbb P_{0,1}(T>t)\,dt.
\]
If the expected meeting time is finite, the transition-law path is Cauchy in \(\ell^1\). Its limit \(\nu\) is a probability, and semigroup contraction and the semigroup identity give \(\nu P_h=\nu\) for every \(h\ge0\). Stationarity on each cut \(\{0,\ldots,r\}\) yields \(\nu_r\lambda_r=\nu_{r+1}\mu_{r+1}\); the generator of the cut indicator is bounded and nonzero only at two states, so this step is valid even with unbounded rates. Hence \(\nu_r=\nu_0\pi_r\), and \(\sum\pi_r<\infty\).

For sufficiency, finite \(\sum\pi_r\) and source uniqueness imply \(\sum c_r^{-1}=\infty\). The finite-interval gambler's ruin probability of reaching \(N\) from \(r\) before zero is \(\sum_{k<r}c_k^{-1}/\sum_{k<N}c_k^{-1}\), which tends to zero, so the embedded chain returns to zero indefinitely. Its holding times there have divergent sum, proving nonexplosion. The nonnegative finite function \(h_r=\sum_{k<r}c_k^{-1}\sum_{\ell>k}\pi_\ell\) satisfies \(Lh=-1\) at \(r\ge1\). Stopping at zero, level \(N\), or time \(t\), and then taking the two increasing limits gives \(\mathbb E_r H_0\le h_r\). For two independent ordered particles the upper particle cannot hit zero before they meet, so their expected meeting time is finite.

## Exact probability in the bounded-variance regime

Let \(U_k\) have the one-step first-passage duration law from level \(k\) to \(k+1\). The source's equation (43) shows that its condition of bounded \(v_n\) is equivalent to \(\sum_k\operatorname{Var}(U_k)<\infty\). Define
\[
 \phi_0(s)=\frac{\lambda_0}{\lambda_0+s},\qquad
 \phi_k(s)=\frac{\lambda_k}{\lambda_k+\mu_k+s-\mu_k\phi_{k-1}(s)}.
\]
By first holding-time and jump decomposition these are the Laplace transforms of \(U_k\) on \(\operatorname{Re}s\ge0\).

For starts \(a<b\), first hits \(H_N^X,H_N^Y\) of any \(N>b\) are independent and atomless. Set \(\sigma_N=\min(H_N^X,H_N^Y)\). Without a meeting before this time, the upper path must win the race; if meeting occurs first, the product strong Markov property makes either path win with conditional probability one half. Consequently
\[
 \mathbb P(T<\sigma_N)=2\mathbb P(H_N^X<H_N^Y).
\]
The left event increases to finite-state coincidence as \(N\to\infty\). This is also true if a path is killed at explosion, because the threshold times then approach the corresponding explosion time and finite-state meetings precede explosion.

By independent increments at successive first-hit times, the difference \(H_N^X-H_N^Y\) has law \(U+Z_N\), where \(U\) is the hit time of \(b\) from \(a\), and \(Z_N=\sum_{k=b}^{N-1}(A_k-B_k)\) with mutually independent \(A_k,B_k\) each distributed as \(U_k\), also independent of \(U\). Bounded variance gives almost-sure and \(L^2\) convergence to a symmetric \(Z\). Since the first holding time of \(U\) is independent exponential of rate \(q_a=\lambda_a+\mu_a\), \(U\) has density bounded by \(q_a\). The limiting difference has no atom at zero and the race identity yields
\[
 w_{ab}:=\mathbb P(T=\infty)=2\mathbb P(U+Z>0)-1=\mathbb P(|Z|<U).
\]

Put \(G_{ab}(t)=\prod_{k=a}^{b-1}\phi_k(-\mathrm{i}t)\) and \(K_b(t)=\prod_{k=b}^\infty|\phi_k(\mathrm{i}t)|^2\). The characteristic function of \(U+Z\) is their product. Uniform convergence on bounded intervals follows from \(1-|\phi_k(\mathrm{i}t)|^2\le t^2\operatorname{Var}(U_k)\). The imaginary part divided by \(t\) is absolutely integrable: near zero use \(|\operatorname{Im}G_{ab}(t)|\le |t|\mathbb E U\); at infinity use the first exponential holding time to bound \(|G_{ab}(t)|\le q_a/\sqrt{q_a^2+t^2}\). The damped sine integral \(\int_0^\infty e^{-\epsilon t}\sin(tx)\,dt/t=\arctan(x/\epsilon)\), Fubini, and passage to the limit give
\[
 w_{ab}=\frac2\pi\int_0^\infty \frac{\operatorname{Im}G_{ab}(t)}t K_b(t)\,dt.
\]
For \(a=0,b=1\), the integrand is simply \(\lambda_0 K_1(t)/(\lambda_0^2+t^2)\). The desired probability of coincidence is \(1-w_{ab}\).

Replace \(K_b\) by its product through \(N-1\) to obtain the value \(w_{ab}^{(N)}=\mathbb P(T\ge\sigma_N)\), decreasing to \(w_{ab}\). The independent remainder \(Z-Z_N\) has variance \(2\sum_{k\ge N}\operatorname{Var}(U_k)\). Since \(U+Z_N\) has density bounded by \(q_a\), a shift by \(r\) changes its positive-sign probability by at most \(q_a|r|\). Average, use Cauchy–Schwarz and the factor two from the race to get
\[
 0\le w_{ab}^{(N)}-w_{ab}
 \le 2q_a\sqrt{2\sum_{k\ge N}\operatorname{Var}(U_k)}.
\]
For the original orthogonal polynomials \(Q_n\) the prior identity \(\phi_k(s)=Q_k(-s)/Q_{k+1}(-s)\) also gives the equivalent polynomial integral in the article. The exact certainty classification and classical ingredients are credited, not counted as new.

## Related Work

The original [1959 paper](https://msp.org/pjm/1959/9-4/pjm-v9-n4-p12-p.pdf) establishes the certainty classification and recognizes positive recurrence as sufficient for finite expectation. The classical coupling inequality is explained by [Thorisson (2000), Chapter 2](https://interacting.math.cnrs.fr/HT_Chapter%202.pdf); [Aldous (1991)](https://doi.org/10.1016/0304-4149(91)90090-Y) gives meeting-time upper bounds in terms of maximal hitting times. The new arguments establish necessity on the infinite state space and the bounded-variance probability formula with its truncation bound.
