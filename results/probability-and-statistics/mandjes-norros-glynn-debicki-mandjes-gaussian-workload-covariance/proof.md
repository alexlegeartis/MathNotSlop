# Exact covariance asymptotics for Gaussian storage (2009, 2011)

## Questions and scope

Mandjes, Norros and Glynn, *On convergence to stationarity of fractional Brownian storage* (2009), [Conjecture 7.1, p. 17](https://arxiv.org/pdf/0908.4472v1#page=17), published p. 1400, [DOI 10.1214/08-AAP578](https://doi.org/10.1214/08-AAP578), conjecture a positive finite limiting constant for the scaled ordinary stationary workload covariance. In the intended case H>1/2 the answer is affirmative, and the theorem below determines the sign throughout H∈(0,1). The source does not repeat the H restriction at the conjecture. The Brownian exponential rate was previously known.

Dębicki and Mandjes, *Open problems in Gaussian fluid queueing theory* (2011), [Conjecture 2.1(i)–(ii), printed p. 269](https://pure.tue.nl/ws/portalfiles/portal/3711674/Metis254811.pdf#page=4), [DOI 10.1007/s11134-011-9237-y](https://doi.org/10.1007/s11134-011-9237-y), conjecture a positive exponential decay rate for the stationary workload correlation when the input variance is regularly varying with index 1, and a positive finite limit for the correlation divided by V(t)/t² when the index is between 1 and 2. Their p. 268 explicitly allows continuous centered Gaussian processes with stationary increments, including integrated stationary Gaussian rates with continuous covariance. The two examples below refute the clauses in precisely this class. No unrelated assumptions or questions from the source are addressed.

The common proof differentiates the Gaussian expectation of two maxima as their underlying cross-covariance increases from zero to its actual value. This turns the covariance into an integral of cross-increment covariances at the maximizing times. Those maximizing times have rapidly decreasing tails, permitting a growing truncation window and the use of asymptotic independence at large time separation.

## Results

Let c>0 and let B_H be the standard two-sided fractional Brownian motion of Hurst parameter H∈(0,1), normalized by Var B_H(t)=|t|^(2H). Define

Q_c(t) = sup_{u≥0}{B_H(t)−B_H(t−u)−cu}.

Let T_c denote the a.s. unique maximizer of u↦B_H(u)−cu on [0,∞). It has a stretched-exponential tail and 0<E T_c<∞. Then

lim_{t→∞} t^(2−2H) Cov(Q_c(0),Q_c(t))
 = H(2H−1)(E T_c)^2.                                      (1)

This holds including H=1/2, in which case the right side is zero. For H≠1/2 it is an actual multiplicative equivalent with the stated signed coefficient. One can also express E T_c = H E Q_c(0)/((1−H)c); thus the positive gamma in the original H>1/2 case is H³(2H−1)(E Q_c(0))²/((1−H)²c²), an explicit expression in terms of the mean workload.

For the 2011 statement use two-sided centered stationary Gaussian Z with covariance:

Case A: R(s)=(1+s²)^(-1).
Case B: R(s)=(1+s²)^(-p/2)(1+ε cos s), where p∈(0,1), 0<ε<1.

Let X(t)=∫_0^t Z(s)ds and use the same definition of Q_c with X in place of B_H. Write T_c for the maximizer of X(u)−cu, again unique with a stretched-exponential tail. The input variance and workload covariance have the asymptotics

Case A:
 V(t)∼π t,
 Cov(Q_c(0),Q_c(t))∼ (E T_c)^2 t^(-2).                    (2)

Case B:
 V(t)∼ [2/((1−p)(2−p))] t^(2−p),
 Cov(Q_c(0),Q_c(t))
 = t^(-p) [(E T_c)^2+ ε cos t |E J(T_c)|²+o(1)],        (3)
 where J(x)=∫_0^x exp(iu)du.

Here 0<E T_c<∞ and E J(T_c)≠0. Equation (2) makes lim log rho(t)/t=0, not a strictly negative value. Equation (3) makes the normalized correlation in clause (ii) have two distinct positive subsequential limits at t=2πn and t=(2n+1)π. Every prescribed index alpha_infty in (1,2) is obtained by p=2−alpha_infty. These examples even have nonnegative, decaying rate covariances and mixing stationary Gaussian shifts (ordinary mixing of events under time shifts, not a claim about a uniform strong-mixing coefficient).

## Proof

### 1. Common workload truncation and uniqueness

Let X be any one of the inputs in the theorem. It is centered, continuous, Gaussian, with X(0)=0 and stationary increments. There is a fixed alpha<2 with Var X(u)≤C(1+u)^alpha for all u≥0; for fractional Brownian motion take alpha=2H, and for the integrated examples this will follow from the variance calculations below. Stationary increments and centeredness give, for every integer j≥0,

 E sup_{j≤u≤j+1} X(u) ≤ E sup_{0≤v≤1}|X(v)| =: C_0 < ∞.

The finiteness follows from the usual Gaussian Fernique bound for the continuous Gaussian process on a compact interval. By the Borell–TIS inequality, for some constants C,a>0, all large j and all x≥0,

 P(sup_{j≤u≤j+1}(X(u)−cu)>x)
 ≤ exp(−a(j+x)^2/(1+j)^alpha).

Indeed sup X(u) ≥ cj+x is necessary for the event, and cj+x−C_0≥c'(j+x) for all sufficiently large j, with c'>0 depending on c. The same bound with a changed a applies to P(sup_{[j,j+1]}(X(u)−cu)≥−cj/2). The latter is summable, so almost surely X(u)−cu tends to −∞ as u→∞. The global maximum is finite and attained at a finite time.

For L>0 put M_L=max_{0≤u≤L}(X(u)−cu), M=M_∞. Both are nonnegative. Put Y_j=sup_{[j,j+1]}(X(u)−cu). Then

 0≤M−M_L≤sup_{u≥L}(X(u)−cu)_+≤sup_{j≥floor L}(Y_j)_+.

For all large L,

 E (M−M_L)^2
 ≤∑_{j≥floor L} E (Y_j)_+²
 =∑_{j≥floor L} ∫_0^∞ 2x P(Y_j>x)dx
 ≤ C ∑_{j≥floor L}(1+j)^alpha exp(−a' j^(2−alpha))
 ≤ C' exp(−a'' L^(2−alpha)).

We used (j+x)²≥j²+x² and integrated a Gaussian tail. The same estimates, including the finitely many small j by Gaussian moments, imply E M^k<∞ for every fixed k>0. Also M is not constant since M≥X(1)−c, an unbounded Gaussian upper tail; hence Var M>0.

Unique maximizing times on a compact interval [0,L] follow by the following direct argument (standard Gaussian argmax uniqueness can also be used). Decompose X(u)=g_L(u) ξ+Y(u), where ξ=X(L)/sqrt(Var X(L)) is standard Gaussian, independent of the continuous Gaussian residual Y, and

 g_L(u)=Cov(X(u),X(L))/sqrt(Var X(L)).

For fBm, g_L(u) is a positive factor times u^(2H)+L^(2H)−(L−u)^(2H), which is strictly increasing on [0,L] for every H∈(0,1). For integrated Gaussian with R(s)>0 at every s, g_L(u) is a positive factor times ∫_0^u∫_0^L R(v−w)dw dv, again strictly increasing. Conditional on the residual path, h(z)=max_{u∈[0,L]}[Y(u)−cu+z g_L(u)] is a finite convex function of z. Wherever h is differentiable, all maximizing u have the same slope g_L(u) (each active affine function supports h). Strict increase gives exactly one such u. Convex h is differentiable except on a Lebesgue-null set, and ξ has a continuous density independently of Y. Thus for each fixed L the maximum is a.s. unique. Intersecting over integer L and using attainment of M proves uniqueness of its maximizing time T. Let T_L be the unique compact maximizer. For almost every sample path T_L=T as soon as L≥T.

Because M_L≥0, P(T_L≥m)≤∑_{j≥floor m}P(Y_j≥0) for m≤L, and is zero if m>L. The same bound holds for T. Consequently there are C,a>0 such that uniformly in L,

 P(T_L≥m), P(T≥m) ≤ C exp(−a m^(2−alpha))

for large m. In particular every moment of T_L is bounded uniformly in L, T_L→T a.s., and E T_L→E T. Finally P(T>0)≥P(X(1)>c)>0, so E T>0.

For the storage process set X_t(u)=X(t)−X(t−u). Stationary increments and Gaussianity give the same law on C[0,L] (and on C[0,∞) locally) as X(u), u≥0. To check covariance, use the stationary increments variance formula Cov(X_t(u),X_t(v))=(V(u)+V(v)−V(|u−v|))/2. Thus Q_c(t)=sup_{u≥0}(X_t(u)−cu) is strictly stationary, has law M, and its truncated version Q_c^L(t) has law M_L. Uniform L² truncation and Cauchy–Schwarz yield

 |Cov(Q_c(0),Q_c(t))−Cov(Q_c^L(0),Q_c^L(t))|
 ≤ C exp(−a L^(2−alpha)).                                  (4)

The constants can change at each step. This is uniform in t. E M² and E M_L² are bounded by the previous calculation.

### 2. Gaussian covariance interpolation, with maximum selectors

For fixed t and L let

 K_t(u,v)=Cov(X_0(u),X_t(v)),       0≤u,v≤L.

For 0≤θ≤1 construct a centered Gaussian pair (A_θ,B_θ) on C[0,L]^2 with the same two marginal covariance functions as X on [0,L], and cross covariance θ K_t. Existence is immediate by mixing independent centered Gaussian vectors: take the actual jointly distributed pair (X_0,X_t), multiply it by sqrt(θ), and add an independent pair of independent copies of X multiplied by sqrt(1−θ). This construction also guarantees continuous paths. Define U_{θ,L},V_{θ,L} as the respective maximizing times of A_θ(u)−cu and B_θ(v)−cv. Each has marginal law T_L. We claim the exact formula

 Cov(Q_c^L(0),Q_c^L(t))
 = ∫_0^1 E[ K_t(U_{θ,L},V_{θ,L}) ] dθ.                      (5)

Here expectation is under the interpolated pair. Proof: choose a common finite time grid containing 0 and L, and temporarily replace max by the smooth function
 f_b(x)=b^(-1)log ∑_j exp(b[x_j−cu_j]), b>0.
 Its gradient is a probability vector. For a finite centered Gaussian pair with fixed diagonal blocks and cross block θK, differentiation of its expectation (Price formula, equivalently Gaussian integration by parts) gives
 d/dθ E[f_b(A_θ) f_b(B_θ)]
 = ∑_{i,j} K_{ij} E[(∂_i f_b)(A_θ)(∂_j f_b)(B_θ)].
 To handle possibly singular covariance, add δI independently to the diagonal covariance blocks, apply the formula with Gaussian densities, integrate from θ=0 to 1, then send δ→0. The density identity has derivative (1/2)∑_{a,b}Σ'_{ab}E∂_{ab}g; cross blocks occur twice and cancel 1/2. f_b grows at most linearly, gradients bounded, so the endpoint expectations and integrated right side converge by Gaussian moment bounds and bounded convergence. At θ=0 the components are independent and at θ=1 they have the actual joint law. Sending b→∞ recovers finite-grid maxima and selects their maximizing coordinates. Ties are null since each distinct pair of grid times differs by a nondegenerate Gaussian variable plus deterministic drift. (For fBm Var difference=|u−v|^(2H)>0; for integrated examples the increment variance is positive by R>0.) The integrand is bounded by max_{i,j}|K_{ij}|, allowing dominated convergence. Finally along grids with mesh→0, maxima converge a.s. and in L², their maximizing times converge to the unique continuous compact maximizers, and the continuous K_t is bounded on [0,L]^2. The same dominated convergence applies to the θ integral. These steps prove (5). Measurability in θ can use the explicit mixture above and least grid maximizing times, so there is no tacit measurable-selector issue.

### 3. Asymptotic independence of selectors on increasing windows

Choose L=L(t)=(log(t+2))^κ, with κ(2−alpha)>1. Then L=o(t); (4) is o(t^(-m)) for every fixed m>0.

In all three input models, K_t(u,v)→0 uniformly for u,v in each fixed compact interval, as follows explicitly from the formulas in §§4–5. For any fixed M_0 and any sequence θ_t∈[0,1], the restrictions of (A_{θ_t},B_{θ_t}) to [0,M_0] converge weakly in C[0,M_0]^2 to two independent copies of X. The laws are tight since the marginals are fixed tight laws; finite-dimensional Gaussian limits follow from convergence of cross covariances to zero. Continuous mapping and uniqueness of the compact maximizers show convergence of the two compact maximizing times to independent copies of T_{M_0}. For t large enough L(t)>M_0. The probability that either full-window maximizer differs from its [0,M_0] maximizer is at most 2C exp(−a M_0^(2−alpha)), by the uniform marginal tail bound from §1; outside the tail event uniqueness makes both coincide. Send M_0→∞ to obtain
 (U_{θ_t,L(t)},V_{θ_t,L(t)}) ⇒ (T_1,T_2)
 with T_1,T_2 independent copies of T. The argument works for every sequence θ_t, so the convergence of expectations of continuous functions of polynomial growth is uniform in θ∈[0,1], using the uniform higher marginal moments and Cauchy–Schwarz for uniform integrability. In particular

 E[U_{θ,L}V_{θ,L}] →(E T)^2,
 E[J(U_{θ,L}) overline{J(V_{θ,L})}]→|E J(T)|²,              (6)

uniformly in θ. Here J continuous and |J(x)|≤x. This is the only independence used; the input blocks are not assumed independent at finite separation.

### 4. Fractional Brownian motion

For t>L the two increments arise on the disjoint intervals [-u,0] and [t−v,t]. Twice differentiating the covariance function off its diagonal, or directly integrating the mixed increment difference of |x|^(2H), yields

 K_t(u,v)=H(2H−1)∫_0^u∫_0^v (t+r−s)^(2H−2) ds dr.

No singularity occurs because t>L. This formula includes H=1/2, when the cross covariance is exactly zero for disjoint Brownian increments. Uniformly on 0≤u,v≤L(t),

 t^(2−2H)K_t(u,v)
 = H(2H−1)uv + O(L(t)^3/t).

Indeed for |r−s|≤L, the scaled integrand differs from 1 by O(L/t); integrate over an area at most L². The error tends to zero. Insert this in (5), apply (6), and then (4) to get (1). When H=1/2, (5) is zero for L<t and (4) gives the limit zero (the source already knows Brownian covariance decays exponentially). Positivity/negativity for the other H regimes follows from E T>0.

Finally define m(c)=E[M(c)] where M(c)=sup_{u≥0}(B_H(u)−cu). Self-similarity gives m(c)=c^(−H/(1−H))m(1). For each c, by uniqueness of the maximizing time and compact attainment, M(c) is differentiable in c with derivative −T_c. For clarity, for h>0
 −T_c≤(M(c+h)−M(c))/h≤−T_{c+h},
 and T_{c+h}→T_c a.s.; for h<0 use the corresponding reversed inequalities. To establish maximizing time convergence, all optimizers for c' near c are confined to a pathwise compact interval because B_H(u)−(c/2)u→−∞; the objective functions converge uniformly there and the limiting maximizer is unique. Also T_{c'}≤T_{c/2} for c'≥c/2 by adding the two defining optimality inequalities; T_{c/2} integrable by §1. Dominated convergence gives m'(c)=−E T_c. Differentiating the explicit scaling identity proves E T_c=H m(c)/((1−H)c). This adds a mean-workload formula for the exact covariance constant. It is not a claim of a closed form for m(1).

### 5. Two integrated Gaussian counterexamples

For p>0, r_p(s)=(1+s²)^(-p/2) is positive definite, by its Gamma integral into the positive definite Gaussian functions e^(−a s²), a>0. The function cos(s) is positive definite (the real covariance of a stationary sinusoid); the pointwise product of positive definite functions is positive definite. Therefore both covariances R in the theorem are continuous positive definite even functions, and they are strictly positive at every s (choose ε<1). They tend to zero as |s|→∞. They satisfy R(0)−R(h)=O(h²); for the corresponding centered stationary Gaussian process Z, fourth moments of increments are O(|h|^4), hence Kolmogorov's criterion gives a continuous version. Existence of a two-sided stationary version follows from the consistent stationary Gaussian finite-dimensional distributions. The stationary shift on this path law is mixing: any two cylinder vectors at diverging separating lags have cross covariance tending to zero, hence their joint Gaussian law tends to the product. For bounded continuous cylinder functions this gives mixing, then L² cylinder approximation gives it for arbitrary events. This statement does not assert a uniform alpha-mixing rate.

Define X(t)=∫_0^t Z(s)ds on the two-sided real line (oriented integral also for t<0). Then X is centered Gaussian with continuous, in fact C¹, paths and stationary increments. Its variance is

 V(t)=2∫_0^t (t−s)R(s)ds, for t≥0.

Since R>0, V is strictly increasing for positive t; as t→0, V(t)~R(0)t². For Case A p=2, ε=0, dominated convergence gives
 V(t)/t=2∫_0^t(1−s/t)r_2(s)ds→2∫_0^∞(1+s²)^(-1)ds=π.
 For Case B p∈(0,1), the nonoscillatory term satisfies
 t^(p−2)∫_0^t(t−s)r_p(s)ds→∫_0^1 (1−x)x^(−p)dx
 =1/((1−p)(2−p)),
 by rescaling s=tx and dominated convergence (bounded by x^-p). The oscillatory term ∫_0^t(t−s)r_p(s)cos(s)ds=O(t), because the primitive F(x)=∫_0^x r_p(s)cos(s)ds is bounded by Dirichlet's test (r_p decreases to zero) and the displayed integral equals ∫_0^t F(x)dx. Therefore the claimed variance asymptotics and the subquadratic growth required in §1 hold. If a reader imposes the separate derivative bound mentioned later in the source, V'(t)=2∫_0^tR(s)ds gives t V'(t)/V(t)→1 or 2−p respectively, so it holds as well.

At disjoint windows t>L, the covariance is

 K_t(u,v)=∫_0^u∫_0^v R(t+r−s)ds dr.

For r_p at large t, uniformly for |z|≤L(t), t^p r_p(t+z)=1+O(L/t+t^−2). The product with 1+ε cos(t+z) is uniformly bounded in this approximation. Thus for Case A,
 t² K_t(u,v)=uv+O(L³/t+L²/t²).
 For Case B,
 t^p K_t(u,v)
 = uv+ε Re[e^(it) J(u) overline{J(v)}]+O(L³/t+L²/t²),
 with J(u)=∫_0^u e^(ir)dr.
 The errors vanish uniformly for u,v≤L(t). As these expansions also imply the fixed-compact cross covariance limit needed in §3, the interpolation argument (5)–(6) gives (2) and (3), with (4) removing the truncation.

To show the oscillatory coefficient genuinely nonzero, note that J(u)=sin u+i(1−cos u). If E J(T)=0, its imaginary part is zero, forcing T∈2π Z almost surely. But on {T>0}, T is an interior maximum for the differentiable function X(u)−cu, hence Z(T)=c. At any fixed positive lattice point 2πk the nondegenerate Gaussian Z(2πk) has probability zero of being equal to c. Countable union gives probability zero that T belongs to a positive lattice point. The event T>0 has positive probability; contradiction. Thus E J(T)≠0. Also |E J(T)|≤E T. The coefficient (E T)^2−ε|E J(T)|² is therefore positive. As Var Q_c(0)>0, Case A has positive polynomial-decaying correlation and lim log rho(t)/t=0. Case B has variance V(t)/t²~[2/((1−p)(2−p))] t^(−p), while its correlation divided by that factor has distinct positive subsequential limits
 [(E T)^2 ± ε|E J(T)|²] (1−p)(2−p)/(2 Var Q_c(0)).
 This completes both literal refutations, including α∞=1 and every α∞ in (1,2).



## Related Work

The Gaussian differentiation theorem is classical: [Price (1958)](https://doi.org/10.1109/TIT.1958.1057444), with a general formulation in [Voigtlaender (2021)](https://doi.org/10.1007/s10959-020-01017-w). Compact Gaussian moment and concentration bounds are standard (see [Adler and Taylor (2007)](https://doi.org/10.1007/978-0-387-48116-6)). Es-Saghouani and Mandjes' [2007 report, Section 5.B](https://ir.cwi.nl/pub/12301/12301D.pdf) and [2009 journal article, Section 5.2](https://doi.org/10.1080/15326340902869887), *On the dependence structure of Gaussian queues*, explicitly use the cross-increment factor uvV''(t)/2 in a different many-sources logarithmic joint-overflow metric. That work does not give the present ordinary workload covariance, which was explicitly conjectured in the 2009 source studied here. Known Brownian covariance and busy-period results are not newly claimed. No earlier exact answer was identified in the checked sources.

## AI Usage and Reviewers

OpenAI Dot developed the interpolation proof, exact coefficient, and two counterexamples. A separate OpenAI Dot mathematical research agent independently checked all proof clauses, the exact 2009 and 2011 source statements and related-work scope. No human or formal proof-assistant verification is claimed.
