## Theorem A (compact set in a classical uniformly convex space)

For every 1<p<2, there exists a compact set C in X=(R³,||·||_p), both a DC set and DC-representable, such that for every α>0 the distance power d_C^α is not locally DC at a single common point 0 outside C. The same holds in ℓ^p, or in any coordinate-isometric super-space with the same norm on these three coordinates. The claimed uniformly convex alternative is therefore false, even in dimension 3. 

### Proof

Take q with 1<q≤1/(p−1). Pick small L>0 and let ℓ_j=L j^(−q), t_j=Σ_{k≥j}ℓ_k, S={0,t_1,t_2,…}. Thus S compact, successive gaps [t_{j+1},t_j] have lengths ℓ_j>0, and Σℓ_j^(p−1)=∞, including every tail. Put
    C={(s,1,s²):s∈S}. 
Clearly C is compact. In A=conv C, the linear functional (x,y,z)↦2s x−z is maximized uniquely at (s,1,s²): on C its value is s²−(x−s)². Thus all C points are extreme in A. The complement B=A\C is convex: no point of C can be an interior point of a nondegenerate segment with endpoints in A. Hence C=A\B is a DC set in the source's exact definition. A is compact convex by finite-dimensional Carathéodory. Moreover C is DC-representable via the classical Euclidean squared distance within R³:
    D(x) = ||x||₂²−sup_{c∈C}(2⟨x,c⟩−||c||₂²)
         = inf_{c∈C}||x−c||₂² .
Both terms are finite continuous convex; equivalence of norms ensures continuity in X. D≥0 and D⁻¹(0)=C. This direct Euclidean identity avoids any convention about indicator functions.

Consider γ(t)=(t,0,t²). It is smooth, γ(0)=0∉C, and for all s∈S
    ||γ(t)−(s,1,s²)||_p^p=1+|t−s|^p+|t²−s²|^p.
Therefore d_C(γ(t_j))=1, and for m_j=(t_j+t_{j+1})/2,
    d_C(γ(m_j)) ≥ (1+(ℓ_j/2)^p)^(1/p).
For any α>0, there is c_α>0 (depending also on fixed p) with (1+h)^(α/p)−1≥c_α h for 0≤h≤1 by mean value theorem. Thus for all sufficiently large j the function F=d_C^α∘γ has F(t_j)=1 and F(m_j)−1≥c ℓ_j^p. In the increasing partition with t_{j+1},m_j,t_j, the upward and downward secants each have magnitude ≥2cℓ_j^(p−1), opposite signs. Its convexity variation K includes a jump of at least 4cℓ_j^(p−1) at m_j; summing over any arbitrarily long finite run of sufficiently large j diverges. Consequently F has infinite K on any [0,r] with r>0.

If d_C^α were DC on a neighborhood of 0, write it locally as difference of continuous convex functions. They are Lipschitz on a smaller ball in X. For each convex Lipschitz h, its composition with a curve γ of bounded convexity on that ball has K≤2 Lip(h)(Lipγ+Kγ), as follows by choosing a subgradient at each interior sampled point and bounding negative successive secant jumps by Lip(h) times the norm of the corresponding velocity difference; telescope to bound total variation. Here γ is quadratic, hence Kγ finite on compact intervals (its secant velocities are (1,0,t_i+t_{i+1})). This would make F have finite K, contradiction. This is equivalent to the standard fact locally DC functions composed with C^{1,1} curves are locally DC. The classical ℓ^p norm is uniformly convex and uniformly smooth for all p∈(1,∞). QED.

## Theorem B (smooth Hilbertizable norm, bounded closed set, straight-line test)

For every p∈(1,2), there exists an equivalent norm N on real ℓ² which is uniformly convex, uniformly smooth, and C∞ off the origin. There is a bounded closed countably infinite set C which is simultaneously a DC set and DC-representable and for every α>0 the distance d_{C,N}^α is not locally DC at 0∉C, already on the line Re_0. Thus the counterexample persists for very smooth norms; the compact-set example above deliberately uses the weaker finite-dimensional C¹ ℓ^p norm. (No claim of a C∞ norm and compact C outside in the same example; compact translated directions admit bounded Hessian neighborhoods.)

### Construction and proof

Use real H=ℓ² with coordinates e_0,e_1,… and ordinary norm |·|. Rescale ℓ_j,t_j as above so t_1≤1/100. Put τ_i=ℓ_i/100>0. Fix a C∞ cutoff χ:[0,1]→[0,1] equal zero on [0,3/4], one on [9/10,1]. For s∈R set
    h_i(s)=(s²+τ_i²)^(p/2)−τ_i^p .
Even, nonnegative, smooth, h_i(0)=0; h_i''(s)=p(s²+τ_i²)^(p/2−2)(τ_i²+(p−1)s²)≥0. On |s|≤1, h_i and h_i' are uniformly bounded. Furthermore h_i' are uniformly Hölder of exponent p−1, as follows from h_i''≤const |s|^(p−2) for s≠0, by τ_i²+(p−1)s²≤s²+τ_i² and negative p/2−1; hence integrate along intervals of fixed length, using integral of |s|^(p−2) ≤const length^(p−1). 

For x≠0 define
    r_i(x)=x_i²/|x|², 
    P_i(x)=χ(r_i(x)) x_i² h_i(x_0/x_i), 
with P_i=0 when x_i=0 (the cutoff vanishes on a neighborhood). Let
    Q(x)=|x|²+ε Σ_{i≥1}P_i(x), Q(0)=0.
Every x≠0 has at most one term with nonzero cutoff because Σr_i≤1 and supports require r_i>3/4. The family of terms is locally finite on H\{0}: for any fixed x there is only a finite set of i with |x_i|≥|x|/4; take a sufficiently small norm neighborhood to ensure all remaining |x_i'|/|x'|≤1/2. Thus Q C∞ away from 0, even and positively 2-homogeneous. On active regions |s|=|x_0/x_i|≤1/√3, so there is uniform upper bound 0≤ΣP_i≤M_0 |x|². Q between |x|² and (1+εM_0)|x|².

Uniform convexity: write Φ_i(x)=x_i² h_i(s), s=x_0/x_i, and for v∈H set b=v_0−s v_i. Its first derivative on active zone is x_i(2h_i(s)v_i+h_i'(s)b); its second derivative is
    D²Φ_i(x)[v,v] = 2h_i(s)v_i² +2h_i'(s)v_i b + h_i''(s)b².
The first and last terms are nonnegative, the middle bounded below by −M_1|v|² uniformly using bound on h_i', |s| and |b|≤(1+|s|)|v|. Also |Φ_i|≤M_2|x|², ||DΦ_i||≤M_3|x|. The first and second derivatives of r_i=x_i²/|x|² have norms ≤A/|x| and B/|x|², uniformly in i (differentiate numerator and denominator, or homogeneity and explicit unit-sphere bounds). Thus cutoff derivatives satisfy the same bounds with constants depending on χ. For D²P_i use product rule:
    χD²Φ_i+2Dχ DΦ_i+Φ_i D²χ.
As χ≥0, this is bounded below by −M|v|² uniformly, including cutoff boundary by smoothness. Since at most one i is nonzero (and at r_i=3/4 cutoff and all derivatives vanish), D²Q(x)[v,v]≥(2−εM)|v|²≥|v|² for ε>0 sufficiently small. Along any line segment avoiding 0 this gives strong convexity of Q, and along a segment crossing 0 the same follows by gluing at 0: since Q=O(|x|²), its Fréchet derivative at 0 is 0, and the one-dimensional first derivatives therefore meet continuously (equivalently use even 2-homogeneity along such line). Therefore Q is convex on H and Q−|x|²/2 convex. The symmetric convex body {Q≤1} with nonempty interior has gauge N=Q^(1/2), a norm equivalent to Euclidean. For N(u)=N(v)=1,
    N((u+v)/2)^2=Q((u+v)/2)≤1−|u−v|²/8.
Using N(w)≤√(1+εM₀)|w| gives uniform convexity of power 2.

Uniform smoothness: on each closed Euclidean annulus a≤|x|≤b (0<a<b<∞), the cutoff and r_i derivatives are uniformly bounded and Lipschitz in i. Here Lipschitz follows directly from explicit rational formulas using bounds on denominators (or short segment staying in slightly enlarged annulus, and large pair distances handled by boundedness). On the active regions |x_i|≥√(3/4)a, so the formula s=x_0/x_i and derivative are uniformly Lipschitz for a pair of points with same sign x_i, and different signs are at distance ≥√3 a. Then the formula for DΦ_i and the product rule for DP_i, using uniform Hölder h_i', shows ||DP_i(x)−DP_i(y)||≤C|x−y|^(p−1) with a constant uniform in i when both are active for same i. For one active and one inactive for same i: either distance ≥fixed a-dependent threshold (uniform boundedness suffices), or x_i,y_i stay away from zero with same sign and s remains bounded; the formula extends with zero χ and Dχ at the inactive endpoint, so same bound applies; h_i' estimate valid on any fixed bounded s-range. Two different active labels can't occur for points arbitrarily close: normalized unit x and y with r_i(x)>3/4, r_j(y)>3/4, i≠j, then |x_i|/|x|>√3/2 while |y_i|/|y|<1/2. Norm of normalized difference ≥(√3−1)/2, hence |x−y|≥a(√3−1)/4. At any pair only up to two active terms contribute to gradient difference. Consequently DQ is uniformly Hölder on the annulus. DN=DQ/(2√Q) also uniformly continuous on every such annulus, and thus in particular on a neighborhood of the N-unit sphere. Integrating derivatives along small segments gives uniform Fréchet differentiability of N on its unit sphere, equivalently uniform smoothness. N is C∞ off0. 

Set
    C={t_i e_0+e_i:i≥1}.
C is Euclidean separated by ≥√2 and bounded, hence closed and bounded in N. Every point c_i is exposed in A=closed conv C by e_i coordinate: c_i has coordinate 1, every other c_j has coordinate 0; a finite convex combination with coordinate tending 1 converges to c_i because C bounded. Thus maximizing coordinate over A uniquely yields c_i. As before A\C convex, so C DC set, and Euclidean squared distance (valid in H, finite continuous convex terms) makes C DC-representable in equivalent N. Origin outside C, Euclidean distance ≥1.

Consider x=t e_0 for 0≤t≤t_1. Difference x−c_i=(t−t_i)e_0−e_i. It has r_i=1/(1+(t−t_i)²)>9/10, hence its only term is exactly Φ_i=h_i(t−t_i). Thus
    N(x−c_i)²=1+(t−t_i)²+ε h_i(t−t_i).
Every term ≥1, and at t=t_i equality attained, so d_{C,N}(t_i e_0)=1. At m_j=(t_j+t_{j+1})/2, for all i we have both |m_j−t_i|≥ℓ_j/2 and |m_j−t_i|≥ℓ_i/2: if i≤j, the first is immediate and the second from intervening gap ℓ_i (or half gap i=j); if i≥j+1, the first holds and ℓ_i≤ℓ_j. Therefore |m_j−t_i|≥50τ_i, and
    h_i(m_j−t_i) ≥ |m_j−t_i|^p−τ_i^p ≥(1−50^(−p)) (ℓ_j/2)^p .
Taking inf over i shows d_{C,N}(m_j e_0)²≥1+cℓ_j^p. Same mean value secant calculation as in Theorem A with exponent α/2 proves infinite convexity variation of d_{C,N}^α on the line for every α>0. Restriction of locally DC function on H to line near 0 DC, so contradiction. QED.


## Original question and scope
Borwein–Giladi, arXiv:1510.04471 (2015), Question 3; revised manuscript Question 2.13; published in Bull. Austral. Math. Soc. 93 (2016), 283–294, DOI 10.1017/S000497271500101X. Both counterexamples resolve the explicitly proposed uniformly convex case negatively, including the DC-set variant. They do not classify all possible norm classes. Asplund's identity is classical in Hilbert norm.

AI Usage: OpenAI Dot developed both proofs and checked the sources. AI Reviewers: The coordinating OpenAI Dot independently checked both constructions and the exact scope. No formal/human claim.
