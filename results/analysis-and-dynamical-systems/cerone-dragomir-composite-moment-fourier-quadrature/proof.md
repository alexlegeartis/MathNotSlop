# Sharp Convergence Rates for the Composite Moment Fourier Rule (2007)

Alexey Kravatskiy · December 27, 2026

## Exact source

P. Cerone & S. S. Dragomir, *Approximating the Riemann–Stieltjes integral via some moments of the integrand*, dated 2 March 2007, RGMIA Research Report Collection 10(2) (2007), original §5 printed/paper PDF page 8, following equation (5.2): https://rgmia.org/papers/v10n2/ASIMI.pdf#page=8 . Section 5 p7 explicitly says f:[a,b]→R Riemann integrable, and throughout paper p>0. The authors ask whether their composite approximation converges uniformly on [a,b] to the finite Fourier transform and its convergence order. Exact journal repeat: Mathematical and Computer Modelling 49 (2009), 242–248, p247/PDF6, DOI10.1016/j.mcm.2008.02.011. This is the original quadrature, not a modified method.

For a<b, real Riemann integrable f, fixed p>0, real t∈[a,b], let e_t(s)=exp(−2πits), F(f)(t)=∫_a^b f(s)e_t(s)ds. Partition P=(a=x_0<…<x_n=b), h_i=x_{i+1}−x_i, h=max h_i. The original approximation is
A_p(P;f,t)=Σ_{i=0}^{n−1} p h_i^{1−p} E(−2πit x_{i+1},−2πit x_i) ∫_{x_i}^{x_{i+1}} (s−x_i)^{p−1} f(s)ds,
E(z,w)=(exp z−exp w)/(z−w) if z≠w and exp w if equal. For 0<p<1 the integrable endpoint singularity is interpreted as the ordinary improper Riemann integral (f bounded; away from left endpoint product Riemann integrable). Refinement means h→0, not merely n→∞. All fixed p>0 covered; no claim about p varying with n.

## Main theorem, full original class

Write T=max(|a|,|b|), L=2πT, D(P,f)=Σ h_i osc_{[x_i,x_{i+1}]} f, c_p=(1/2)∫_0^1 |1−p u^{p−1}|du. For all partitions,
sup_{t∈[a,b]} |F(f)(t)−A_p(P;f,t)| ≤ (c_p+Lh/2) D(P,f).
Consequently uniform convergence holds for all Riemann integrable f. For p≠1, c_p>0 and no universal vanishing rate depending only on mesh is possible even for each fixed continuous f with constants allowed to depend on f. More exactly, for arbitrary prescribed sequence r_n>0 with r_n→0, on the uniform partitions h_n=(b−a)/n there is real continuous f for which sup_n sup_t |F−A_p|/r_n=∞. For p=1, c_1=0 so every Riemann integrable f has error o(h); the uniform operator error order on unit supnorm ball is Θ(h) along uniform partitions. There is no universal smaller specified rate r_n=o(h_n), even with constants depending on a fixed continuous f. These assertions precisely distinguish pointwise-in-f convergence and worst-case function classes. For an individual f the D(P,f) estimate is informative, and is ≤(b−a)ω_f(h) when f continuous, giving O(h^α) for α-Hölder (p≠1), O(h^{1+α}) for α-Hölder (p=1); no separate optimal Hölder constants are asserted.

### Proof of convergence

Let I_i=[x_i,x_{i+1}], and denote the ordinary normalized uniform average by m_i(g)=1/h_i∫_{I_i}g. Define m_{i,p}(g)=∫_0^1 p u^{p−1} g(x_i+h_i u)du. The exponential mean E in the source is exactly m_i(e_t), including t=0. Substitution s=x_i+h_i u gives
A_p=Σ h_i m_i(e_t)m_{i,p}(f).
Exact subtracting and adding h_i m_i(e_t)m_i(f) yields
F−A_p=Σ h_i[m_i((f−m_i(f))(e_t−m_i(e_t)))+m_i(e_t)(m_i(f)−m_{i,p}(f))].
This avoids integrating against df (which need not exist in bounded variation) and uses the original numerical formula literally.

On I_i, |e_t(s)−m_i(e_t)|≤(L/h_i)∫_{I_i}|s−v|dv≤Lh_i/2, by the Lipschitz bound |e_t(s)−e_t(v)|≤2π|t||s−v|. Since |f−m_i(f)|≤osc_i f, the covariance term modulus is ≤Lh_i osc_i f/2. Also m_i(1)=m_{i,p}(1)=1, and subtracting the midpoint of inf and sup of f on I_i yields |m_i(f)−m_{i,p}(f)|≤(osc_i f)/2∫_0^1|1−pu^{p−1}|du=c_p osc_i f. Since |m_i(e_t)|≤1, summing proves the displayed uniform bound.

The Darboux criterion gives D(P,f)→0 for every sequence of meshes tending to zero. Explicitly fix a reference partition Q with D(Q,f)<ε. The common refinement P∪Q has D≤D(Q,f). Only cells of P intersecting internal points of Q can contribute an excess between D(P,f) and D(P∪Q,f); at most |Q| such cells, their total lengths ≤|Q|h, each oscillation bounded by 2||f||∞. Therefore limsup D(P,f)≤ε, and ε arbitrary. All theorems' upper conclusions follow.

### Sharp absence of a better universal rate

Fix uniform P_n, h_n=(b−a)/n. Work in real Banach space C[a,b] with supnorm. Given t_0∈[a,b] and complex phase ζ with |ζ|=1, define the continuous real linear functional
L_n(f)=Re(ζ (F(f)(t_0)−A_p(P_n;f,t_0)))=Σ ∫_{I_i} f(s)[g(s)−p((s−x_i)/h_n)^{p−1}m_i(g)]ds,
g(s)=Re(ζe_{t_0}(s)).
The norm of a linear functional given by a real L¹ density on C[a,b] is exactly its L¹ norm; e.g. continuous bounded approximations to the sign of the density in its finite absolute-value measure yield equality. The kernels are integrable even for p<1. 

If p≠1 choose any t_0 (zero allowed) and ζ so g at some interior point equals1. Then g≥1/2 on a fixed nondegenerate closed subinterval J⊂(a,b). For each full uniform cell contained in J, its kernel differs from m_i(g)[1−pu^{p−1}] by g(s)−m_i(g), with L¹ norm ≤Lh_n²/2. Thus its L¹ norm is at least m_i(g)·2c_p h_n−Lh_n²/2 ≥ c_p h_n−Lh_n²/2. For all sufficiently fine meshes, the sum on full cells inside J tends to a strictly positive lower bound (covered length≥|J|−2h_n). Hence ||L_n||≥c>0. For any r_n→0, uniform boundedness applied to L_n/r_n implies a fixed real continuous f has sup_n |L_n(f)|/r_n=∞. This proves no prescribed mesh rate tending to zero, despite convergence for each f. The operator error norm is Θ(1), from the earlier bound and D≤2(b−a)||f||∞.

If p=1 choose nonzero t_0∈[a,b] (possible since interval nondegenerate) and phase ζ such that g' at some interior point is nonzero. On a closed nondegenerate J⊂(a,b), g' has constant sign and |g'|≥κ>0. For a full uniform cell in J, m_i(g)=g(s_i) for some s_i∈I_i by continuity. Then |g(s)−m_i(g)|≥κ|s−s_i|, whose integral ≥κ h_n²/4, using the elementary minimum of the integral of distance over an interval. The union of full cells covers length≥|J|−2h_n, hence ||L_n||≥(κ/4)h_n(|J|−2h_n). Applying uniform boundedness to L_n/r_n for any r_n=o(h_n) proves that no prescribed smaller rate holds for every fixed continuous f. Combined with O(h_n) operator estimate and all-individual o(h), this gives the exact distinction. 

## Companion: smooth functions, leading error terms

For fixed f∈C¹[a,b] and uniform mesh h_n, uniformly in t∈[a,b],
p≠1: (F−A_p)/h_n → ((1−p)/(2(p+1)))∫_a^b f'(s)e_t(s)ds.
p=1: (F−A_1)/h_n² → (1/12)∫_a^b f'(s)e'_t(s)ds.
Here e'_t is derivative in s, i.e. −2πit e_t(s). In particular the corresponding O(h) and O(h²) rates on C¹ are sharp: f(s)=s gives a nonzero limiting coefficient at a nonzero t_0∈[a,b] avoiding the discrete zeros of ∫ e_t and of e_t(b)−e_t(a). (For p≠1, if t=0 available, the coefficient is already nonzero there.) This companion determines the asymptotic numerical order in the paper's linear-example regime rather than falsely extending it to the full Riemann integrable class.

Proof: Taylor f(x_i+h u)=f(x_i)+h u f'(x_i)+o(h) uniformly i, 0≤u≤1, by uniform continuity of f′. Analogously e_t(x_i+h u)=e_t(x_i)+h u e'_t(x_i)+O(h²), uniformly i,u,t because second derivatives bounded on the compact t interval. Both weighted and unweighted normalized averages of remainders preserve their uniform orders. Hence m_i(f)−m_{i,p}(f)=h(1/2−p/(p+1))f'(x_i)+o(h), while covariance O(h²) follows from the uniform O(h) variation of both factors. In exact identity each h-weighted cell leading bias, after dividing by h, gives standard Riemann sums for f′e_t, with remainder o(1) uniform in t. Coefficient 1/2−p/(p+1)=(1−p)/(2(p+1)). For p=1 bias vanishes exactly. Taylor centered functions give covariance h² f'(x_i)e'_t(x_i)∫_0^1(u−1/2)²du+o(h²)=h² f'(x_i)e'_t(x_i)/12+o(h²); divide total by h² and use uniform Riemann sum convergence for jointly continuous integrands. This proves both formulas. 


## Related Work
Cerone and Dragomir's original report and journal article derive the Stieltjes moment rule (2007, 2009). [Dragomir and Abelman (2013)](https://doi.org/10.1186/1029-242X-2013-154) treats other Stieltjes formulas with smooth integrands and bounded-variation integrators. Here the exact rule is unchanged; the full Riemann-integrable class requires no bounded variation. The rate impossibility uses the classical uniform boundedness principle (Rudin, *Functional Analysis*, 2nd ed., 1991).

## AI Usage
An OpenAI research agent retrieved and checked the original quadrature formula and question, derived the covariance-bias identity and Darboux estimate, established the sharp qualitative rate limitations using real error densities and the uniform boundedness principle, and derived the smooth-input asymptotic formulas.

## AI Reviewers
An independent OpenAI reviewer checked the original report and journal question, normalization and endpoint-integrability issue, uniform Darboux estimate, sharp lower error-density estimates and uniform boundedness argument, and the first- and second-order smooth asymptotics. Targeted priority searches were also independently checked. No human or proof-assistant verification is claimed.
