# Smooth positive quasiconcave densities need not have Dupin floating bodies

Original question: [Nagy, Schütt and Werner (2018), Problem 8](https://arxiv.org/pdf/1809.10925#page=38).

## Theorem

For every integer d≥2 and every prescribed α∈(0,1/2), there is an even everywhere-positive real-analytic probability density f on R^d whose every upper level set at nontrivial positive level is compact and has smooth boundary with strictly positive principal curvatures, yet whose Dupin floating body at level α does not exist. (For t≥max f or t≤0 the empty/singleton/whole-space level sets carry the usual vacuous convexity conventions.) In d=1 the Dupin interval always exists for positive even density, and at α=1/2 the origin is a degenerate Dupin body in every dimension for even continuous law.

### 1. Quantile obstruction

For a positive continuous probability density P and nonzero u, let q(u) be the unique real t for which P(u·X≥t)=α. Existence/uniqueness: atomless linear projections; any nonempty open slab has positive mass because f>0; tail tends to 1 and 0 at endpoints. The quantile is positive for α<1/2 when P is centrally symmetric and homogeneous q(λu)=λq(u) for λ>0. If a nonempty compact convex Dupin body C existed, each exterior supporting halfspace {u·x≥h_C(u)} would have mass α. Hence h_C(u)=q(u) for every nonzero u. In particular q must be subadditive. We only need a strict violation q(e_1+e_2)>q(e_1)+q(e_2).

### 2. A two-layer box mixture yields strict violation at any α

Fix d≥2, α∈(0,1/2). Choose ε>0 with ε<α/4 (and ε<1), M>max{2,2(1−α)/(1−2α)}. Define two origin-symmetric boxes
I=[−1,1]×[−ε,ε]×[−1,1]^{d−2}, O=[−1,1]×[−M,M]×[−1,1]^{d−2}.
Let P0=(1−2α) Uniform(I)+2α Uniform(O). Let (X,Y) be its first two coordinates; the X marginal is uniform [−1,1], independent of Y (which is the stated mixture of two uniforms). Define A=1−2α+α/4, B=α/4, C=1−α. Then A+B=1−3α/2<C. All thresholds lie strictly in the required ranges: 0<A<1, ε<B<M, C±ε∈(−1,1), and C±1∈(−M,M). Direct tail calculations:
P0(X>A)=(1−A)/2=7α/8<α.
P0(Y>B)=2α·(M−B)/(2M)=α(1−B/M)<α.
For Z=X+Y, the inner contribution conditional on Y is (1−C+Y)/2 with mean (1−C)/2=α/2, by the threshold bounds; the outer contribution conditional on X is (M−C+X)/(2M) with mean (M−C)/(2M). Thus
P0(Z>C)=(1−2α)α/2+α(1−C/M)>α
by the choice of M. These three strict inequalities are open in total variation. Therefore every positive density sufficiently close to P0 in L1 has q(e1)<A, q(e2)<B, q(e1+e2)>C, giving strict non-subadditivity. For a numerical rational illustration α=1/4, ε=1/20, M=4, thresholds A'=11/20, B'=1/10, C'=7/10 also work: respective tails 9/40, 39/160, 9/32, i.e. .225, .24375, .28125, with A'+B'=.65<.70. Exact inner tail formula at C' remains valid. General proof does not depend on these special numbers.

### 3. Analytic positive approximation with nested strictly positively curved level sets

It is important that merely convolving P0 with a mollifier would not guarantee strict quasiconcavity. Use a single analytic scalar parameter with all sublevels strictly convex instead.

Put c=log(M/ε)>0, m a positive integer, and ψ_m(s)=s^{2m}+s²/m. For x∈R^d let T_m(x) be the unique nonnegative solution of
T=Σ_{i≠2} ψ_m(x_i)+ψ_m(ε^{-1} exp(−c(T−1)) x_2).
For fixed x, move RHS to the left: F(T)=T−sum−ψ_m(w(T)), derivative
F'(T)=1+c w(T) ψ'_m(w(T))≥1.
At T=0, F≤0; as T→∞, F→∞ because w(T)→0. Hence exactly one root T≥0, zero iff x=0. Analytic implicit-function theorem at every x (including x=0) shows global real-analytic T. Even sign separately in each coordinate.

For t>0, monotonicity of F gives exact sublevel
K_{m,t}={x: Σ_{i≠2}ψ_m(x_i)+ψ_m(ε^{-1}exp(−c(t−1))x_2)≤t}.
The left side is a proper strictly convex real-analytic function with Hessian bounded below by a positive constant for fixed t (each ψ''≥2/m), and unique minimum at 0. Its gradient is nonzero on positive level. Consequently K_{m,t} is a compact convex body, smooth boundary, positive definite second fundamental form. The K_{m,t} are strictly nested because F increasing and T continuous.

For fixed t=1,2, as m→∞, the indicators of K_{m,t} converge a.e. to indicators of I and O respectively. Indeed each term ψ_m(s) tends to 0 if |s|<1 and diverges if |s|>1; coordinate threshold on x2 is ε exp(c(t−1))=ε or M. Boundary coordinate hyperplanes are null. Also all K_{m,t} contained in box |x_i|≤t^{1/(2m)} (i≠2), |x2|≤ε exp(c(t−1)) t^{1/(2m)}. Dominated convergence gives L1 indicator and volume convergence, with limits positive. Thus the mixture of uniforms on K_{m,1}, K_{m,2} with same weights converges in L1 to P0.

For fixed m choose L>c+1. Define f_{m,L} as the normalized positive function
g_{m,L}(x)= (1−2α)/|K_{m,1}| · 1/(1+exp(L(T_m(x)−1)))
          + 2α/|K_{m,2}| · 1/(1+exp(L(T_m(x)−2))).
Each term is a strictly decreasing real-analytic positive function of T_m, so g and normalized f are real-analytic, even, positive everywhere, and all nontrivial positive upper level sets are K_{m,t} with t∈(0,∞). Integrability and L1 convergence as L→∞ for fixed m: on T≤3 the g are uniformly bounded on a compact set. For T>3 and L≥L0>c, logistic terms ≤exp(−L0(T−2)). From the bounding box above,
|K_{m,t}| ≤ 2^d ε exp(c(t−1)) t^{d/(2m)}.
Sum over integer shells k≤T<k+1; the upper bound for integrals of exp(−L0(T−2)) is convergent by L0>c. Pointwise away from T=1,2 (smooth hypersurfaces null), the logistics tend to corresponding indicators. Dominated convergence yields g_{m,L}→the two-uniform mixture on K_{m,1},K_{m,2} in L1, including total integral→1. Dividing by the integral yields same L1 convergence for normalized f. First select sufficiently large m, then L; the strict three inequalities in §2 survive. This f is precisely the desired counterexample to Problem8. No unproved limit interchange.

Optional stronger finite-moments variant: replace both logistic profiles by the strictly decreasing analytic soft step exp(−exp(L(T−t))). This has the same indicator limit away from T=t, strict monotonicity, and the same L1 argument (for T>3, exp(−exp(L(T−2)))≤exp(−L0(T−2)) for L≥L0, since exp(s)≥s). Now all moments of every finite order are finite for one chosen m,L: |x|^p on a shell is at most polynomial times exp(pcT), which the new superexponential tail dominates. No corresponding all-moments assertion is made for logistic profiles at fixed L.

## Scope

This is an answer to Problem8 and the 2022 repetition only. The construction is not s-concave with s finite as required in Problem7 (no proof toward that separate question). It does not claim that a single f fails at *every* α simultaneously (rather for every α one chooses an f), nor addresses the unrelated polytope floating-body inverse problem or generalized depth characterization. The usual convex floating body intersection remains nonempty; indeed symmetry gives positive q on sphere, continuity of probabilities/quantiles implies uniform positive lower bound, hence the intersection contains a ball, and it is bounded by the coordinate q's. Failure is of the Dupin property, not nonexistence of depth level sets.
