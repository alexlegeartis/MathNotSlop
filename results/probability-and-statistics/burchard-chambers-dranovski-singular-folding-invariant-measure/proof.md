# Proof

## Main theorem

Write S¹=ℝ/ℤ through x→e^{2πix}. Choose linearly independent u,v∈S¹ making angle πβ where β irrational (e.g. β=√2−1). For λ∈(0,1), p∈(0,1)\{1/2}, choose four positive masses
μ({u})=λp, μ({−u})=λ(1−p),
μ({v})=μ({−v})=(1−λ)/2.
Their folding chain satisfies (C1),(C2), and its unique invariant probability is purely singular and non-atomic, of full topological support. In particular choose λ=1/2,p=2/3: explicit masses 1/3,1/6,1/4,1/4. The stationary law is singular continuous, not simply unequal to σ.

Proof of conditions: u,v span ℝ², so each nonzero x has some nonzero dot product with u or v, and one of the opposite directions yields a positive dot product. Thus open hemispheres cover. R_vR_u is rotation by angle 2πβ (switching orientation merely negates β); irrational rotations are dense in SO(2), adjoining R_u gives dense subgroup O(2). Theorem 2 supplies unique full-support probability.

## 1. Stationary-current decomposition

For a fixed direction w and a∈(0,1), write P_{w,a}ν=a(F_w)_#ν+(1−a)(F_{−w})_#ν for finite measures. Pointwise as multisets,
{F_{±w}(x), R_w F_{±w}(x)}={x,R_w x}.
The equality includes x on crease, with repeated entries. Thus for either sign of w, (I+(R_w)_#)(F_{±w})_#ν=ν+(R_w)_#ν. By linearity, each finite signed current J_{w,a}:=P_{w,a}ν−ν obeys (R_w)_#J_{w,a}=−J_{w,a}.

Set J_u=P_{u,p}ρ−ρ and J_v=P_{v,1/2}ρ−ρ. Stationarity gives λ J_u+(1−λ)J_v=0, so J_u also anti-invariant under R_v. Consequently (R_vR_u)_#J_u=J_u. A finite signed measure invariant under an irrational rotation on S¹ is a scalar multiple of Haar measure: test its Fourier coefficients at integers k≠0, each multiplied by e^{±2πikβ}≠1, so vanishes; uniqueness of Fourier coefficients by density of trigonometric polynomials. Since J_u(S¹)=0 (or anti-invariance), the scalar is zero. Then J_v=0. Thus
P_{u,p}ρ=ρ and P_{v,1/2}ρ=ρ.
This uses stationary currents, not an independence assumption on reflections. It holds for arbitrary finite signed measures stationary under this convex combination. Moreover P_{v,1/2}=(I+(R_v)_#)/2 on measures, so ρ is R_v-invariant.

## 2. Absolute continuity is impossible

Suppose ρ has Lebesgue density f≥0 of integral 1. On open H_u (x·u>0), the density of (F_u)_#ρ is f(x)+f(R_u x) by reflection invariance of σ, and the density of (F_{−u})_#ρ is zero. On the opposing hemisphere the signs reverse. The separate stationarity identity implies, for σ-almost all x,
f(R_u x)=c^{s(x)}f(x), c=p/(1−p)≠1, s(x)=−1 if x·u>0 and +1 if x·u<0.
The crease consists of two points, negligible. Also f(R_v x)=f(x) a.e. Write T=R_vR_u. Then f(Tx)=c^{s(x)}f(x) a.e., and the set {f=0} is T-invariant modulo σ-null sets. Irrational rotation ergodicity and normalization imply f>0 a.e. It is finite a.e. because integrable.

Define the measurable unit-modulus function g(x)=exp(iπ log f(x)/log c) on the full-measure set. The previous identity implies g(Tx)=−g(x) a.e., since exp(±iπ)=−1. But no nonzero L²(σ) function is an eigenfunction of an irrational rotation of eigenvalue −1. Indeed, each Fourier coefficient ghat(k) solves (e^{2πikβ}+1)ghat(k)=0, impossible factor zero for any integer k, so all coefficients zero. Completeness in L² contradicts |g|=1 a.e.

For finite folding maps, both absolutely continuous and singular finite measures are preserved as classes by every pushforward. Each F_w acts by identity or reflection on the two Borel hemispheres, so it sends null sets to null sets; its inverse images of null sets are also null (subset of null set plus reflection). Consequently each component of the Lebesgue decomposition of ρ is stationary under the same kernel, by uniqueness of the decomposition. A positive absolutely continuous mass could be normalized to an invariant AC probability, which was just ruled out (and would also violate uniqueness in Theorem 2). Thus ρ is purely singular.

The argument works for every irrational β and every nontrivial p, not requiring a Liouville angle or asymptotic approximation. When p=1/2, both pairs even and source Proposition7.1 gives σ, sharply distinguishing the case.

## 3. No atoms (optional strengthened conclusion, direct proof)

Let m(x)=ρ({x}). Separate pair stationarity gives exact equalities at singleton points, even at a crease. Off the crease,
m(R_u x)=c^{s(x)}m(x), m(R_v x)=m(x).
At the crease R_u x=x, the same equation is valid defining s(x)=0. Thus
m(T^n x)=m(x)c^{S_n(x)}, S_n(x)=sum_{j=0}^{n−1}s(T^j x).
The step function s equals ±1 on opposing semicircles, zero at their two endpoints. It has mean zero and finite total variation, so Denjoy–Koksma already bounds S_q at convergent denominators (classical and credited below). Here is a self-contained coarse bound: in circle turns, given coprime p_k/q_k with |β−p_k/q_k|<1/q_k², for every j<q_k the points x+jβ and x+j p_k/q_k have circle distance <1/q_k. The rational orbit consists of q_k equally spaced grid points. At most three grid points fall within distance ≤1/q_k of each of the two crease points (for small denominators q_k≤2 the bound holds trivially); points outside those neighborhoods cannot change the value of s along the perturbation. Therefore the sum changes by at most 12. On a rational grid of q_k points, counts on two complementary open semicircles differ by at most two: if q_k even, antipodal pairs cancel; if odd, each open semicircle contains either floor(q_k/2) or ceil(q_k/2) points except at boundaries, whose s value is zero. Thus |S_{q_k}(x)|≤14 uniformly in x,k. Exact numerical bound not important; the denominator sequence is unbounded and T^{q_k}x are distinct for irrational β. If m(x)>0, every m(T^{q_k}x)≥m(x)min(c^{14},c^{−14})>0, contradicting finite mass. No atoms.

The stationary probability is thus concentrated on a Haar-null Borel set despite giving every open arc positive mass.


## Classical antecedent

Conze–Guivarc’h (2000), §5.3 p.473, [primary source](https://matwbn.icm.edu.pl/ksiazki/cm/cm84/cm84214.pdf#page=17), established the same singular half-circle quasi-invariance example for irrational rotations, and §5.1 and Corollary 5.8 treat bounded-variation cocycles and non-atomicity. The contribution here is its realization through the folding-specific current split. The source's own dichotomy and uniqueness are credited. Version 1 Theorem 2 and Proposition 6.1 establish uniqueness and full support; v2 Theorem 2 includes both.
