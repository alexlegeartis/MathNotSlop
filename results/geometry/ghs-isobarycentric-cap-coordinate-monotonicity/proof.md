# The isobarycentric cap ratio is strictly coordinatewise monotone (Gilboa–Haim-Kislev–Slomka, 2022)

**Original:** Gilboa, Haim-Kislev and Slomka, [Isobarycentric Inequalities, §5.1](https://arxiv.org/pdf/2202.07527#page=18) (2022 preprint; IMRN 2023). The question is whether the cube cap ratio is coordinatewise monotone in the absolute barycenter coordinates. We prove strict monotonicity on the interior and a continuous zero extension to the boundary.

## Theorem

Let U uniform on C=[−1,1]^n. For x∈(−1,1)^n let V(x) be the maximal probability of a measurable set E⊂C with barycenter E[U|U∈E]=x; V(0)=1. Then
R(x)=V(x)/∏_{j=1}^n sqrt(1−x_j²)
is even in each coordinate and strictly decreases as any nonzero |x_i| increases, with the remaining coordinates fixed. It extends continuously by zero to the boundary. In particular V(x)<∏sqrt(1−x_i²) for x≠0. We also obtain, independently and quantitatively stronger for volume alone, V(x)≤∏(1−x_i²), strict for x≠0. The normalized probability differs from volume by constant 2^n.

### 1. Cap and one-coordinate identity

Take any interior x≠0 and a nontrivial optimal cap E={a·U≥c} supplied by GHS Theorem1.1, with a unit nonzero normal. Write P=V(x)>0 and q=E[a·U−c|E]=a·x−c>0. The sign of a_i agrees weakly with x_i, since conditional on U_i=u the cap probability is a monotone function of u in the sign of a_i; a nonincreasing density on [−1,1] has nonpositive mean (pair u and −u, or covariance), and if a_i=0 the conditional U_i remains uniform. In particular x_i>0 implies λ=a_i>0.

Fix i with x_i>0. Let Y=∑_{j≠i}a_j U_j independent of U_i, p(t)=Pr(Y≥t), Q(t)=∫_t^∞p(s)ds=E[(Y−t)_+], b=c+λ, and g(u)=p(c−λu) for −1≤u≤1. Then
P=(1/2)∫_{−1}^1g(u)du, x_i=[∫u g(u)du]/[∫g(u)du].
Since Q(c−λu)=Q(b)+λ∫_{−1}^u g(v)dv, Fubini gives
q P=E[(a·U−c)_+]=(1/2)∫_{−1}^1Q(c−λu)du
=Q(b)+(λ/2)∫_{−1}^1(1−v)g(v)dv.
Thus
q=λ(1−x_i)+Q(b)/P.                                     (1)

### 2. Strict derivative inequality from log-concave hazard

We show
(q/λ) x_i < 1−x_i².                                      (2)
If p(b)=0, then Q(b)=0 and (2) follows immediately from x_i(1−x_i)<(1+x_i)(1−x_i). If Y is degenerate, x_i>0 requires a nontrivial coordinate cap U_i≥c/λ with c>−λ, hence b lies above the degenerate Y value (zero), so this case applies. If p(b)=1, b is at or below the lower support endpoint of Y, and c≤inf Y−λ, so the entire cube satisfies E up to a null set. This contradicts x_i>0.

It remains that 0<p(b)<1. Y is a sum of one or more independent scaled uniforms with nonzero scales, so has log-concave density positive on the interior of its interval support, continuous there (including the single-uniform case internally), and p is log-concave by Prékopa. Thus h=−p'(b)/p(b)>0 is finite and log-concavity implies p(b+t)≤p(b)e^{−ht} for t≥0. Consequently Q(b)≤p(b)/h.

Put L=λh>0. The log-concave nondecreasing function g has derivative log g at u=−1 from the right equal to L, hence w(u)=g(u)e^{−Lu} is nonincreasing. Relative to the probability density proportional to e^{Lu} on [−1,1], weighting by this w tilts the mean down: covariance of an increasing variable u and nonincreasing w is ≤0 (integrate (u−v)(w(u)−w(v)) twice). So x_i≤m(L), the mean of the exponential tilt of the uniform law. Its derivative m'(s)=variance under the tilt <1 at every finite s (strictly positive density on the interval, never concentrated at the endpoints), and m(0)=0. Thus m(L)<L. Also g(u)≥g(−1)=p(b) on the interval, so
P(1−x_i)=(1/2)∫_{−1}^1 (1−u)g(u)du≥p(b).
Combining gives
x_i Q(b)/λ ≤ x_i p(b)/(λh)= x_i p(b)/L < p(b) ≤ P(1−x_i).
Use (1) to obtain strict (2). This argument includes all signs/zero coefficients and endpoint threshold cases through the separate p(b)=0,1 cases.

### 3. Global coordinate monotonicity without differentiability of cap parameters

First V is continuous on the open cube. If x_r→x, choose their maximizing caps (at zero use full cube), with unit normals a_r and thresholds c_r in bounded range, pass to a subsequence of normals/thresholds converging to a,c. A limiting cap of zero probability is impossible for interior target x: then threshold equals maximum a·y on the cube, and a_r·x_r≥c_r forces a·x≥h_C(a), impossible in interior. Hyperplanes have zero volume, so indicators of caps converge a.e. to a positive-volume limiting cap; passing in measures and moments gives barycenter x. By the elementary maximizing-halfspace argument (or GHS Lemma2.1 / Theorem1.1), every cap with barycenter x is maximal: if E={a·U≥c} and A has same barycenter, ∫(a·U−c)(1_E−1_A)≥0 because signs are matched on differences, and the integrals equal (a·x−c)(P(E)−P(A)); since a·x−c>0, P(E)≥P(A). Thus limiting cap volume is V(x); all subsequences force continuity. If x=0, any proper nonempty cap has E[a·U|cap]>0 by symmetry of a·U and truncation at a threshold above its minimum, so only full cube is a maximizing cap at zero, consistent with continuity.

At an interior x≠0, define the convex dual upper envelope
Ψ_x(z)=E[(1+(a/q)·(U−z))_+].
For every set A with barycenter z, P(A)=E[(1+(a/q)·(U−z))1_A]≤Ψ_x(z), hence V(z)≤Ψ_x(z). For z=x the positive part is precisely the cap indicator times its positive affine weight, since 1+(a/q)·(U−x)=(a·U−c)/q, and Ψ_x(x)=V(x). The integrand is Lipschitz in z and has derivative except on a zero-volume hyperplane, so ∂_i Ψ_x(x)=−(a_i/q)V(x). Therefore the upper right Dini derivative of log V in coordinate i is ≤−a_i/q (touching upper bound, since V positive interior). For x_i>0, (2) implies
D^+_i log R(x) ≤ −a_i/q + x_i/(1−x_i²) <0.
Along every positive coordinate segment the continuous log R is nonincreasing and, in fact, strictly decreasing. For clarity, if a continuous real function has nonpositive upper right Dini derivative at every point of an interval, subtract ε t to make it strictly negative. If the modified function increased between any two endpoints, its minimum on that closed interval would occur before the right endpoint, where the upper derivative must be nonnegative; contradiction. Let ε↓0. Strict derivative excludes constant subintervals. Continuity extends monotonicity to coordinate zero, and cube reflection symmetry makes V, hence R, even in each coordinate. This proves the exact §5.1 monotonicity with strictness, no smooth optimal parameter map assumption.

### 4. Stronger elementary volume bound and boundary extension

This companion gives V(x)≤∏(1−x_i²) and ensures continuous zero extension of R to the closed-cube boundary. Let U_1 uniform [−1,1], M(s)=E e^{sU_1}=sinh(s)/s. For s>0, m(s)=(log M)'=coth s−1/s∈(0,1), and direct differentiation yields
m'(s)=1−m(s)²−2m(s)/s>0,
the positivity also being its tilted variance. Thus 2m(s)/(1−m(s)²)<s. Let J(t)=−log(1−t²), |t|<1. The derivative J'(t)=2t/(1−t²) is strictly increasing with range R. For s>0, the unique δ(s) solving J'(δ)=s therefore exceeds m(s). Since J^*(s), the Legendre transform of J, has derivative δ(s), and J^*(0)=log M(0)=0, integration gives log M(s)<J^*(s) for s>0; evenness covers negative s and equality at zero. Consequently for every t select s=J'(t); then s t−log M(s)≥J(t), strict t≠0.

For any measurable A⊂C with positive volume and barycenter x, Jensen gives, for any s∈R^n,
P(A)e^{s·x}≤E[e^{s·U}1_A]≤E e^{s·U}=∏ M(s_i).
Taking s_i=J'(x_i) proves P(A)≤exp(−∑J(x_i))=∏(1−x_i²), strict if some x_i≠0. As x approaches any boundary point, R(x)≤∏ sqrt(1−x_i²)→0. This also supplies a direct stronger bound than GHS Problem1.2, and equivalently an elementary solution of earlier centered parallelepiped gauge log-Minkowski inequality with equality only if centered M itself is a parallelepiped parallel to gauge: normalize reference parallelotope to cube; centered target M has coordinate supports [-a_i,b_i], affine rescaling its bounding box to cube gives barycenter x_i=(a_i−b_i)/(a_i+b_i), hence |M|≤∏4a_i b_i/(a_i+b_i)≤2^n∏sqrt(a_i b_i), strict if any a_i≠b_i. Equality in latter requires x=0 and full bounding volume, so M centered box. This is offered as a direct elementary strengthening/alternative, not a newly counted original inequality, since October2026 centered log-Minkowski preprint claims all-dimensional general theorem.

AI Usage: OpenAI Dot located and checked the primary question, derived the tail identity and hazard argument, the touching envelope, and the volume-only estimate. AI Reviewers: a separate root OpenAI Dot agent independently checked the source and proof and passed them. No human refereeing or formal verification is claimed.

