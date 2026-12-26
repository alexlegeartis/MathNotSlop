# Steiner symmetrization can increase the largest random triangle angle (Pinelis, 2016)

Original [Conjecture on p. 2](https://arxiv.org/pdf/1608.04455v3#page=2), arXiv:1608.04455v3 (2016). The stochastic inequality is refuted by a positive-curvature analytic shear of the disk. See the [typeset source](note.tex) for the complete proof.

## 1. Near-equilateral shape asymptotic
Identify R² with C; omega=e^{iπ/3}, a=bar omega=1−omega and b=omega. For a planar convex body K define
F(K)=∫_{K×K}|x−y|² 1_K(a x+b y) d²x d²y.
The third point z=a x+b y gives the upper (positive orientation for base x→y) equilateral completion of x,y.

Let E_η be the set of third vertices ζ of a triangle (0,1,ζ) having every angle ≤π/3+η. Take 0<η<π/12. Each angle is ≥π/3−2η, so the sine rule bounds both nonbase sides away from 0 and ∞, and as η↓0 both lengths tend to 1 uniformly; equivalently E_η lies within shrinking neighborhoods of the two equilateral vertices omega, bar omega. Its upper- and lower-half-plane portions are reflections of one another and have the same finite positive area m_η (positive since an equilateral triangle satisfies all three inequalities strictly when η>0, and angles are continuous away from degenerate triples). E_η has no degenerate triangles for these thresholds.

For fixed x≠y, put z=x+(y−x)ζ; the real Jacobian in ζ is |y−x|², and similarity preserves angles. If z_+=a x+b y and z_−=b x+a y are neither on ∂K, then
(1/m_η) ∫_{E_η} 1_K(x+(y−x)ζ) d²ζ → 1_K(z_+)+1_K(z_−).
Indeed for sufficiently small η each of the two shrinking neighborhoods lies entirely in or outside K according to its completion point. This holds for almost every (x,y)∈K², because ∂K has Lebesgue area zero and for fixed x the maps y↦z_± are invertible similarities, while the diagonal x=y has four-dimensional measure zero. The normalized quantity is bounded by 2. Fubini and dominated convergence, and the exchange x↔y, give the exact limit
lim_{η↓0} P(φ_{3,K}≤π/3+η)/m_η = 2 F(K)/|K|³.             (1)
No asymptotic for m_η is needed, just positive and common to all K.

## 2. Shape expansion of F about the disk
Write B={|x|≤1}, let K_ε be an area-preserving radial family with radius ρ_ε(θ)=1+ε f(θ)+O(ε²) uniformly, |K_ε|=π, and smooth real f. In applications f=cosθ or sin(4θ), so f² integral is π. We show for f=sin(mθ) or cos(mθ), m≥1,
F(K_ε)−F(B)=3π (I_m−I_1) ε²+o(ε²),
I_m=∫_0^{2π/3} (2−2cosδ) cos(mδ) dδ.                     (2)

Use the cyclic trilinear functional
T(g_1,g_2,g_3)=∫ |x−y|² g_1(x)g_2(y)g_3(z) d²x d²y, z=a x+b y.
It is cyclically symmetric: (x,y)↦(y,z) is complex linear with determinant −a and real Jacobian |a|²=1; a y+b z=x since ab=1 and a+b²=0; equilateral side lengths agree. Put U=1_B, H=1_{K_ε}−U. Then
F(K_ε)−F(B)=3T(H,U,U)+3T(H,H,U)+T(H,H,H).                  (3)

### Single shell
Let J(r)=∫_{y∈B, a x+b y∈B} |x−y|² d²y for |x|=r. Rotation invariance ensures dependence on r only. It is C¹ near r=1. Specifically choose x=(r,0); the second disk for y is centered at −b^{-1}a x=e^{iπ/3} x. Rotate coordinates so their centers are (0,0),(r,0). In these coordinates the first point x is (r/2,−√3r/2). The disk lens is invariant under s↦r−s, t↦−t. Integrating t and using this reflection gives
J(r)=4∫_{r/2}^1 sqrt(1−s²)(s²−r s+r²) ds
       +(4/3)∫_{r/2}^1 (1−s²)^{3/2} ds,   0<r<2.
This expression is C¹ around r=1.

Since ∫ H=|K_ε|−|B|=0 exactly,
T(H,U,U)=∫_{0}^{2π}∫_{1}^{ρ_ε(θ)} (J(r)−J(1)) r dr dθ
 = (ε²/2) J′(1) ∫ f² + o(ε²).
Signed oriented radial integrals accommodate both signs of ρ−1. Taylor expansion is uniform since radii are uniformly close to 1. In particular no unspecified second-order radial term enters; exact area preservation removes it. Equivalently, if ρ=1+ε f+ε²k+o(ε²) then 2∫k+∫f²=0, which precisely cancels the constant J(1) term.

### Double shell
In polar variables x=r e^{iθ}, y=s e^{iφ}, each signed H radial integral is the oriented interval from 1 to ρ_ε. Substitute r=1+t(ρ_ε(θ)−1), s=1+u(ρ_ε(φ)−1), with t,u∈[0,1], keeping signs of Jacobians ρ−1. Their product divided by ε² tends to f(θ)f(φ), uniformly bounded; all other factors are bounded. At r=s=1, δ=φ−θ mod 2π,
|a e^{iθ}+b e^{iφ}|²=2+2cos(δ+2π/3)≤1
iff δ∈[0,2π/3]. The transition endpoints δ=0 or 2π/3 have zero angular measure; at every other pair the indicator 1_B converges. Dominated convergence therefore gives
lim_{ε→0} ε^{-2}T(H,H,U)
=∫_0^{2π}∫_0^{2π/3} f(θ)f(θ+δ)(2−2cosδ) dδdθ.
For f sine or cosine of integer frequency m, ∫_0^{2π}f(θ)f(θ+δ) dθ=π cos(mδ), hence this limit is π I_m.

### Triple shell
All three H factors nonzero implies x,y,z have radii in [1−C|ε|,1+C|ε|]. For such x,y, the difference between z=a r e^{iθ}+b s e^{iφ} and a e^{iθ}+b e^{iφ} is at most 2C|ε|. Thus |1+2cos(δ+2π/3)|≤C′|ε|. The function 1+2cos(δ+2π/3) has only the two simple zeros δ=0, 2π/3 mod2π; derivatives have absolute value sqrt(3). Hence the set of permitted δ has measure O(|ε|). Radial integrations for x,y each have length O(|ε|), weight |x−y|² is bounded, and angular θ unrestricted. This bounds |T(H,H,H)| by O(|ε|³). Therefore no simultaneous shell-boundary term contributes at second order.

### Translation comparison
For translated disks B+ε(1,0) the radius expansion is ε cosθ+sqrt(1−ε² sin²θ)=1+ε cosθ+O(ε²), exact area π. The functional F is translation invariant because a+b=1. Thus (3) and the expansions for m=1 give
0=(3π/2)J′(1)+3π I_1,
i.e. J′(1)=−2 I_1. Substituting for arbitrary mode yields (2).

The required coefficients are
I_1=5sqrt(3)/4−2π/3,
I_4=7sqrt(3)/20.
Indeed integrate 2cosδ−2cos²δ for I_1 and 2cos(4δ)−cos(3δ)−cos(5δ) for I_4. Their difference 2π/3−9sqrt(3)/10 is strictly positive (π>3 and sqrt(3)<2 suffice).

## 3. Explicit direct single-step counterexample
Let g(x)=8x³−4x and
K_ε={(x,y): |x|≤1, |y−ε g(x)|≤sqrt(1−x²)}.
This is the image of the disk under the global analytic shear (x,y)↦(x,y+εg(x)), determinant 1, so area is exactly π. It contains the origin in its interior. Since g′′(x)=48x and (sqrt(1−x²))′′=−(1−x²)^(−3/2), for |ε|<1/48 its upper graph is strictly concave and lower graph strictly convex on −1<x<1, with endpoints matching; hence K_ε is convex. Its boundary is the analytic regular simple closed curve (cos t, sin t+ε g(cos t)), C²-close to unit circle, consequently strictly positive curvature everywhere for sufficiently small |ε|, including poles. All its vertical fibers have exactly the same lengths as disk B and the vertical Steiner symmetral is exactly B.

The radial radius is determined by r²−2ε r sinθ g(r cosθ)+ε²g(r cosθ)²=1. At ε=0, r=1 and the r-derivative is 2. Uniform implicit-function theorem on the compact circle gives smooth radial expansion
ρ_ε(θ)=1+ε sinθ g(cosθ)+O(ε²)=1+ε sin(4θ)+O(ε²).
(The actual radial boundary equals this nearby solution because the convex K_ε contains the origin and converges uniformly to the disk.) Therefore by (2),
F(K_ε)−F(B)=3π(2π/3−9sqrt(3)/10) ε²+o(ε²)>0
for every sufficiently small nonzero ε.

Fix one such ε. Since areas agree, (1) implies for all sufficiently small η>0,
P(φ_{3,K_ε}≤π/3+η)>P(φ_{3,B}≤π/3+η).
Taking complements and noting S_{e2}K_ε=B gives
P(φ_{3,S_{e2}K_ε}>π/3+η)>P(φ_{3,K_ε}>π/3+η),
the strict reverse of Pinelis. This explicit single symmetrization refutes his full universal conjecture.


## Scope

The counterexample uses three points in a planar body and thresholds immediately above π/3. It does not settle Hall’s acute-angle question or challenge Pinelis’s proved asymptotic elongation monotonicity. AI-generated research, independently reviewed by a separate AI; no formalization or external peer review claimed.
