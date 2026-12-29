# An exact criterion for Brownian persistence on irregular sampling grids (2013)

Alexey Kravatskiy

## Theorem (complete deterministic sampling criterion)

Let B be standard Brownian motion. Let a_n>0 be deterministic with a_n->infinity. For each N, list the distinct numbers log a_1,...,log a_N in increasing order as

 t_{0,N} < t_{1,N} < ... < t_{m_N,N}.

Let M_N=max_{1<=n<=N}a_n, A_N=log M_N, u_N=log a_N and T_N=t_{m_N,N}-t_{0,N}. Write the positive neighboring logarithmic gaps d_{j,N}=t_{j,N}-t_{j-1,N}, 1<=j<=m_N. For epsilon>0 let

 H_N(epsilon)=sum_{1<=j<=m_N} d_{j,N} 1_{d_{j,N}>=epsilon}.

Here T_N and A_N both tend to infinity, since the finite positive minimum over all a_n is attained and eventually fixed. The following three conditions are equivalent:

 (i) Pr(B_{a_n}<=1, 1<=n<=N)=a_N^(-1/2+o(1));
 (ii) A_N/u_N -> 1 and for every epsilon>0, H_N(epsilon)/T_N -> 0;
 (iii) A_N/u_N -> 1 and
       (1/T_N) sum_j d_{j,N} min{d_{j,N},1} -> 0.

In particular for nondecreasing sampling times, the first condition in (ii)/(iii) is automatic. Only the time spent in gaps bounded away from zero has to be negligible as a fraction of the full logarithmic interval; it is not necessary that the largest gap tends to zero. The same criterion holds with any fixed finite real barrier in place of 1, including 0. For the original question take a_n=kappa(n).

For nondecreasing sampling, for instance a_n=exp(n^alpha) with any 0<alpha<1, the gaps tend to zero and the criterion applies, resolving also the subexponential special case in Remark 2.2.13. A polynomially comparable staircase with fixed positive logarithmic gaps fails the condition, while sporadic fixed gaps occupying o(T_N) are harmless. These are consequences of the one full criterion, not extra historical counts.

The proof gives the quantitative two-sided comparison for any finite strictly ordered log grid of span T and neighboring gaps d_j:

 log P_zero <= -log 2 - sum_j f(d_j),                         (1)
 log P_zero >= -T/2 + C_0 + c_epsilon sum_{d_j>=epsilon} d_j, (2)

where P_zero denotes the zero-barrier survival probability, f(d)=-log ||Q_d|| with Q_d the compressed stationary Ornstein–Uhlenbeck transition (defined below), f(d)>=0 and f(d)/d->1/2 as d->0; C_0 is a universal finite constant and c_epsilon>0 depends only on epsilon. The second inequality expresses the uniform logarithmic gain from disregarding crossings inside sufficiently large sampling gaps, regardless of neighboring gaps or the geometric arrangement of the grid. It is the key necessary estimate beyond uniform-grid persistence theory.

## 1. Brownian sign samples as stationary Ornstein–Uhlenbeck samples

Let U(t)=-e^{-t/2}B(e^t) for all real t. This is a stationary centered Gaussian process with variance 1 and covariance exp(-|t-s|/2). Its transition over duration d>0, conditional on U(t)=x, is normal of mean r x, variance 1-r², r=e^{-d/2}. It is the stationary Ornstein–Uhlenbeck process with generator (d²/dx²-x d/dx)/2. This follows directly by independent Brownian increments: U(t+d) is rU(t) plus an independent centered normal term of variance 1-r². Its marginal law gamma is standard normal.

For any finite positive collection of ordinary Brownian sample times, remove repeats and sort their logarithms. The probability of all B at those times being nonpositive equals the probability of U being nonnegative at the corresponding ordered log times. Every marginal is continuous, so positive and nonnegative signs have equal probability at finitely many times. Stationarity translates the first log time to 0; the event depends only on the neighboring gaps d_j>0. We write P_zero for this probability in the following estimates.

## 2. The compressed transition, upper bound, and dense limit

Let L²(gamma) denote the real Hilbert space on the whole line with standard Gaussian measure. Let H be its closed subspace of functions zero on (-infinity,0). Identify H with L²((0,infinity),gamma), and write Q_d for the compression to H of the OU transition P_d, so for x>0

 (Q_d v)(x)= integral_0^infinity p_d(x,y)v(y)dy,

where p_d(x,y) is the Gaussian transition Lebesgue density with mean r x and variance 1-r². Let 1_+ denote the constant one on the positive half-line, zero on the negative half-line. The OU semigroup P_d is selfadjoint on L²(gamma) by detailed balance; it is positive semidefinite because P_d=P_{d/2}²; and it is a contraction. Therefore Q_d is likewise selfadjoint, positive semidefinite and a contraction on H. Its norm r_d equals its largest quadratic-form value over unit vectors in H. By the Markov property, iterating the compressed transitions yields

 P_zero = <1_+, Q_{d_1} ... Q_{d_m} 1_+>_H
        <= ||1_+||² prod_j ||Q_{d_j}||
        = (1/2) prod_j r_{d_j}.

Taking logarithms proves (1). The product need not be selfadjoint, but the norm inequality uses only Cauchy–Schwarz and submultiplicativity, not a simultaneous eigenbasis of the compressed operators.

The dense uniform-grid fact f(d)/d->1/2 is already known, by Aurzada–Mukherjee (2023) Remarks 3.8–3.9 (exp-decay correlations) and also from Feldheim–Feldheim–Mukherjee uniform-grid convergence under spectral density decay, as discussed in Related Work. We provide a short proof for this OU case to keep the arbitrary-grid argument self-contained. No novelty is asserted for the dense uniform-grid fact.

Let H_k be the normalized probabilists' Hermite polynomials, orthonormal in L²(gamma), with P_d H_k=e^{-kd/2}H_k, k>=0. This classical identity follows by the generating function of the normal distribution (or the explicit transition). For any f in H with norm 1 and Hermite coefficients a_k,

 <f, P_d f> = sum_{k>=0} e^{-kd/2}|a_k|².

The function g(x)=x on x>0, zero for x<0, satisfies Q_d g(x)>=e^{-d/2}g(x) for x>0 because E_x[U(d)1_{U(d)>0}] >= E_x U(d)=e^{-d/2}x. Its quadratic form after normalization yields r_d>=e^{-d/2}. Also r_d<=1. Thus (1-r_d)/d<=1/2 and f(d)>=0. We show

                   lim_{d->0}(1-r_d)/d=1/2.                 (3)

For any sequence d_j->0 choose f_j in H of norm 1, with Hermite coefficients a_{k,j}, whose quadratic-form value is at least r_{d_j}-d_j². Then

 E_j := sum_{k>=0} [(1-e^{-k d_j/2})/d_j] |a_{k,j}|²
      <= (1-r_{d_j})/d_j+d_j <= 1/2+d_j.

For each fixed K>=1 the coefficient tail satisfies

 sum_{k>=K}|a_{k,j}|² <= C d_j/(1-e^{-K d_j/2}),

whose limsup over j is at most 2C/K. Together with boundedness of each finite coefficient vector, a diagonal subsequence argument yields strong convergence in L²(gamma): extract convergent coefficients for every finite k; the uniform asymptotic tail bound makes that subsequence Cauchy. The limit f belongs to H and has norm 1. If the original d_j was chosen to realize the liminf in (3), the near-optimizer difference at most d_j implies

 liminf_j (1-r_{d_j})/d_j
   = liminf_j E_j
   >= (1/2) sum_{k>=0} k |a_k|²,                              (4)

by first taking any finite sum of coefficients to the limit and then increasing K. The sum is finite because E_j is bounded.

For completeness the Gaussian Dirichlet form identity gives sum k|a_k|²=integral |f'|² d gamma. Indeed H_k'=sqrt(k)H_{k-1}; the Hermite truncations of f and their derivatives converge in L²(gamma) using the finite energy sum. On every compact interval the Gaussian density is bounded above and below by positive constants, so the limiting derivative is the ordinary weak derivative and f is locally Sobolev H¹ with continuous representative. Since f is zero on the negative half-line, its trace at zero is zero and its derivative is zero almost everywhere there. Set w(x)=f(x)-f(-x), an odd Gaussian H¹ function. Its two summands are supported on opposite half-lines, and their weak derivatives likewise have disjoint support up to a null point. Consequently ||w||²=2||f||²=2 and integral |w'|² d gamma=2 sum k|a_k|². The classical Gaussian Poincaré inequality, applied to mean-zero w, gives integral |w'|² d gamma>=||w||²=2. Thus the right side of (4) is at least 1/2. This proves (3). Since r_d->1, -log r_d/(1-r_d)->1 whenever r_d!=1; alternatively use the Taylor expansion uniformly for 1-r_d=O(d). We conclude f(d)/d->1/2.

No use of the sharp correction at d=0 is required.

## 3. A grid-independent lower bound from the continuously killed OU process

For x,y>0 the transition density of OU additionally killed upon first reaching zero during (0,d] is

 k_d(x,y)=p_d(x,y)-p_d(x,-y).

This is the reflection principle, which can be seen directly by writing OU started at x as e^{-t/2}(x+W(e^t-1)) with standard Brownian W started at zero. Positivity to time d is positivity of x+W up to e^d-1; the killed Brownian density is the difference of the unrestricted densities at the endpoint and its reflection. Scaling the endpoint by e^{-d/2} produces exactly the stated formula. It is strictly positive for x,y>0 and satisfies detailed balance with gamma, either from the symmetric full OU kernel relative to gamma and evenness of gamma, or by the explicit Gaussian formula.

Let h(x)=x for x>0. The killed OU transition operator satisfies

 integral_0^infinity k_d(x,y) h(y)dy = e^{-d/2} h(x).          (5)

Indeed substitute y->-y in the reflected term, obtaining the entire line's first moment of the Gaussian transition. Hence the Doob h-transformed Markov kernel

 R_d(x,dy)=e^{d/2} [h(y)/h(x)] k_d(x,y)dy, x,y>0,             (6)

has total mass one. Its stationary probability is

 pi_h(dx)=2 x² gamma(dx), x>0,

because gamma is symmetric with second moment one. By detailed balance of k_d, multiplying by h(x)h(y) shows pi_h(dx)R_d(x,dy)=pi_h(dy)R_d(y,dx). Consequently pi_h is invariant for each d separately, so a chain Y_0,...,Y_m started at pi_h and propagated by R_{d_1},...,R_{d_m} has this same marginal at every index, even though its transitions can be nonhomogeneous.

The ratio of unrestricted and killed transition densities is explicitly

 b_d(x,y)=p_d(x,y)/k_d(x,y)
         = 1/[1-exp(-2rxy/(1-r²))], r=e^{-d/2}.               (7)

This follows by dividing the reflected Gaussian density by the original one. Every b_d(x,y)>1. Substituting k_d as expressed by (6) and p_d=b_d k_d in the positive-grid probability integral gives the exact identity

 P_zero = (1/2) e^{-T/2}
          E[ 1/(Y_0 Y_m) * prod_{j=1}^m b_{d_j}(Y_{j-1},Y_j) ],
 T=sum_j d_j.                                                 (8)

To check the normalization, start the integral with gamma(dx_0)=pi_h(dx_0)/(2 x_0²). Each killed density becomes e^{-d_j/2}(x_{j-1}/x_j) R_{d_j}. The ratios telescope to x_0/x_m and the initial factor leaves 1/(2 x_0 x_m). Formula (8) holds for every finite grid; the expectation is finite because its value equals a finite survival probability times 2e^{T/2}.

Apply Jensen's inequality for the logarithm to the positive random product in (8). Each endpoint has marginal pi_h and E_pi_h |log x|<infinity (density behaves like x² at zero and decays Gaussian at infinity). For fixed d, also log b_d is integrable under any Y pair with these marginals: for v>0,

 1-e^{-v} >= (1-e^{-1}) min(v,1),

and (7) gives log b_d(x,y)<=C_d+(-log x)_++(-log y)_+, a finite marginal integral. Thus, with a universal finite constant C_0=-log 2-2 E_pi_h log x, we obtain

 log P_zero >= -T/2+C_0+sum_j E log b_{d_j}(Y_{j-1},Y_j).      (9)

No independence of adjacent ratio factors is used. It is exactly their shared stationary marginal law that provides the uniform per-gap estimate.

Fix epsilon>0. Choose a finite M>0 so that pi_h((0,M])>=3/4. Both endpoints in every pair have marginal pi_h; hence by the union bound their joint probability of both being at most M is at least 1/2, uniformly over d and over all grid neighbors. On that event, with r=e^{-d/2}, (7) implies

 log b_d(x,y) >= L(d):=-log(1-exp[-2r M²/(1-r²)]).

For every d>0, L(d)>0 and is continuous. As d->infinity, 2r M²/(1-r²) = 2M² e^{-d/2}(1+o(1)); since 1-e^{-v}~v as v->0, L(d)=d/2-log(2M²)+o(1). Thus on [epsilon,infinity), L(d)/d is bounded below by some strictly positive number (positive continuous on a finite initial compact interval and tending to 1/2 on the tail). It follows that for each fixed epsilon there is c_epsilon>0 such that

 E log b_d(Y_{j-1},Y_j) >= c_epsilon d, whenever d>=epsilon.

For d<epsilon we retain the universal nonnegative lower bound. Combining with (9) proves (2). In particular, P_zero>=exp(C_0-T/2) for every finite grid, including arbitrary arrangements of tiny and large gaps.

This stationary transformed-chain lower bound controls the entire irregular grid. A comparison of regular-grid exponents alone would not give necessity of our condition: it would not, by itself, control the heterogeneous product when comparatively large gaps are separated by arbitrary dense clusters. Formula (8) and the marginal Jensen estimate do so.

## 4. A fixed Brownian barrier changes no logarithmic-span exponent

Return to ordinary Brownian times a_n. Because a_n>0 and a_n->infinity, a_*:=min_{n>=1}a_n>0 exists and is attained among a finite prefix. It is independent of N, and eventually equals the least sampled time. Let P_b(N)=Pr(B(a_n)<=b, all n<=N) for a fixed finite b.

We first take b>=0. Then P_b(N)>=P_0(N). Under changing the normal variable B(a_*) of variance a_* to B(a_*)-b, leaving all Brownian increments after a_* unchanged, all sampled B values are translated by -b. Their joint event of zero-barrier survival is the original b-barrier event. Independence of B(a_*) from later increments gives the exact scalar Gaussian change of measure

 P_b(N)=E[1_{A_0} exp(-b B(a_*)/a_* - b²/(2a_*))],

where A_0 is the event of zero-barrier survival under the original Brownian motion. For any p>1, Hölder's inequality and the elementary Gaussian moment generating function give

 P_b(N) <= P_0(N)^(1-1/p) exp[(p-1)b²/(2a_*)].

Therefore

 0<=log P_b(N)-log P_0(N)<= (-log P_0(N))/p + (p-1)b²/(2a_*).

By (2) with the nonnegative sum discarded, -log P_0(N)<=T_N/2-C_0. Taking p=max(2,sqrt(T_N)) gives a bound O_b,a_*(sqrt(T_N)+1), uniform over all sampling grids drawn from this sequence. In particular

                    log P_b(N)=log P_0(N)+o(T_N).             (10)

To extend to b<0, shift by -b from the Gaussian law of B(a_*)-b and apply the same Hölder inequality with signs reversed; the shift density has the identical moment bound under the shifted Gaussian. More directly, first Hölder in the forward shift gives log P_b <= (1-1/p) log P_0 + C(p-1); then use the inverse shift to give log P_0 <= (1-1/p) log P_b + C(p-1). The latter implies -log P_b <=[ -log P_0 + C(p-1)]/(1-1/p)=O(T_N) with p=max(2,sqrt(T_N)), and the two inequalities together show absolute log difference O_b,a_*(sqrt(T_N)+1). Thus (10) holds for any fixed finite real barrier, including the original b=1. The proof uses only a one-dimensional density shift at a fixed positive time, with no error dependence on the number, order, or spacing of samples.

## 5. Proof of the equivalences

The logarithmic span T_N=A_N-log a_* for all sufficiently large N, hence T_N->infinity.

Suppose (ii). It suffices by (10) to show log P_0(N)/T_N -> -1/2. Inequality (2) already gives liminf log P_0/T_N >=-1/2. Given any eta>0, choose epsilon>0 so small that f(d)>= (1/2-eta)d whenever 0<d<epsilon, by the dense limit proved above. Since H_N(epsilon)=o(T_N), the total length of these smaller gaps is T_N-o(T_N). All other f(d)>=0. Applying (1) gives

 log P_0(N) <= -log 2 - (1/2-eta)(T_N-o(T_N)).

Take limsup after division by T_N and then eta->0 to obtain the desired limit. By A_N/u_N->1 and T_N/A_N->1, the limit with denominator u_N=log a_N is also -1/2. This proves (i), including b=1 (or any fixed b).

Conversely suppose (i) with barrier b=1; the same reasoning works for any fixed b. The probabilities P_b(N) are nonincreasing in N even when the sampling times themselves are not ordered, since the corresponding events are nested. Take an index k_N<=N with a_{k_N}=M_N. As M_N->infinity and each fixed finite prefix is bounded, k_N->infinity. Since (i) holds along all sufficiently large integers, it holds along k_N as well. Hence, writing u_N=log a_N and A_N=log M_N,

 (1+o(1)) u_N = -2 log P_b(N)
              >= -2 log P_b(k_N)=(1+o(1)) A_N.

Also u_N<=A_N and both diverge to positive infinity. Dividing and using positivity gives A_N/u_N->1. It follows that log P_b(N)/T_N ->-1/2. By (10), log P_0(N)/T_N ->-1/2. If for some epsilon>0 the fraction H_N(epsilon)/T_N did not tend to zero, choose a subsequence on which it is bounded below by a strictly positive constant. Inequality (2), after division by T_N, would then raise the liminf of log P_0/T_N on that subsequence strictly above -1/2, a contradiction. Thus every such fraction tends to zero. Both conditions in (ii) follow, proving necessity even for nonmonotone repeated sample times.

Finally write L_N=(1/T_N) sum_j d_j min(d_j,1). If (ii), for 0<epsilon<1 split the sum at epsilon to bound L_N<=epsilon+H_N(epsilon)/T_N. Taking limsup and epsilon->0 gives L_N->0. Conversely min(d,1)>=min(epsilon,1)>0 for every d>=epsilon, so H_N(epsilon)/T_N <= L_N/min(epsilon,1). This proves equivalence of (ii) and (iii).

Repeated sampling times impose no additional constraint and were deleted only inside each finite prefix's sorted distinct list; this exactly preserves the event. The separate maximum-log condition is essential only because the original normalizes using its last indexed time, rather than the largest time sampled so far. The proof does not assume monotonicity. If finitely many zero times are permitted, they may be discarded at barrier 1 or 0; the general fixed real barrier theorem is stated for positive sampling times.


## Original question and related work

Baumgarten, *Persistence of sums of independent random variables, iterated processes and fractional Brownian motion*, TU Berlin dissertation (2013), [Chapter 6, p. 129](https://d-nb.info/1035276445/34#page=129), asks for which functions tending to infinity the Brownian persistence probability has exponent −1/2 relative to the final sampling time. This is separate from the preceding weighted-sum conjecture and the uniform-grid exponent question. The complete criterion above answers it. Aurzada–Baumgarten [2011](https://arxiv.org/abs/1101.4857) earlier treated polynomial and subexponential sufficient conditions, staircase obstructions and geometric-grid operator bounds. Uniform-grid persistence and corrections were studied by Majumdar–Bray–Ehrhardt [2001](https://arxiv.org/abs/cond-mat/0011290) and Ehrhardt–Bray–Majumdar [2002](https://doi.org/10.1103/PhysRevE.65.041102). The dense-grid limit is known from Aurzada–Mukherjee [2023](https://arxiv.org/abs/2003.01192), Remarks 3.8–3.9, and Feldheim–Feldheim–Mukherjee [Theorem 5(II) and Remark 6](https://arxiv.org/abs/2112.04820). Mendonça–Smii [2026, Corollary 5.7](https://arxiv.org/abs/2608.17927v2) use the latter for a different stable-OU question. Classical reflection and the ground-state transform are not claimed as new. The heterogeneous long-gap estimate and full irregular-grid criterion are the contribution.

## AI Usage
OpenAI Dot developed the argument and prepared the exposition.

## AI Reviewers
A different OpenAI Dot research agent independently checked the original statement, complete mathematical proof, and scoped priority. No formal verification or human review is claimed.
