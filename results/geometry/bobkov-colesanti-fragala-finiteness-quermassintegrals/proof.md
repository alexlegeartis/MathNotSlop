# Finiteness profiles of functional quermassintegrals (Bobkov–Colesanti–Fragalà, 2012)

## Exact primary
S. G. Bobkov, A. Colesanti, I. Fragalà, "Quermassintegrals of quasi-concave functions and generalized Prékopa–Leindler inequalities," arXiv:1210.6364 v1 Oct23 2012; Manuscripta Math. 143 (2014), 131–169, DOI 10.1007/s00229-013-0619-9. Direct primary §3.1 p13 https://arxiv.org/pdf/1210.6364v1#page=14 asks to characterize functions in Qⁿ whose all quermassintegrals are finite. Same wording in institution's accepted manuscript https://re.public.polimi.it/retrieve/e0c31c0e-a16a-4599-e053-1705fe0aef77/Quermassintegrals%20of%20quasi-concave%20functions_11311-756436_Fragala%27.pdf#page=14. The source immediately treats radial example 3.2 and gives sufficient radial-envelope condition Prop3.3, followed by equivalent finiteness of all W_i and integral of parallel-sup thickening in Thm3.4. Our result gives a direct criterion ordinary boundedness and intrinsic integrability and a complete profile classification, not a restatement of the existing thickening equivalence.

Source Qⁿ = nonzero upper-semicontinuous quasi-concave f:Rⁿ→[0,∞] with f(x)→0 at ∞. For t>0, K_t={f≥t} is compact convex or empty. The functional W_i(f)=∫₀∞W_i(K_t)dt is Def3.1. Use W_i(∅)=0.

## Theorem
Let H=aff{f>0}, m=dim H. All n+1 functional quermassintegrals of f are finite iff
sup f < ∞ and ∫_H f\,dH^m <∞.
Here H^m is m-dimensional Lebesgue measure on H, counting measure on a point for m=0, and the supremum is pointwise (not an ambient essential supremum).

More generally let Q_j(f)=∫₀∞V_j(K_t)dt, with intrinsic volumes V_j independent of ambient dimension and V_0(nonempty compact convex)=1. Then Q_j=0 for j>m, while on {0,…,m} the finite indices form an interval of integers, possibly empty. Every such interval is realized by a radially decreasing function on H extended by zero to Rⁿ, including bounded examples whenever the interval contains 0. Thus this class has exactly the stated finiteness profiles. In ambient W_i convention use j=n−i and binom(n,j) W_{n−j}=κ_{n−j} V_j.

## Proof
The positive-level sets are nested. Since H is the affine hull of {f>0}, select m+1 affinely independent points of positive f and then a finite t0>0 no greater than their f values (if all are infinite take t0=1). Their simplex is in K_{t0}, so when m≥1 choose a∈H and 0<r≤R with a+rB_H⊂K_{t0}⊂a+R B_H (B_H unit ball in the vector space H−a). Consequently K_t−a contains rB_H for 0<t≤t0, and is contained in R B_H for t≥t0 when nonempty. Every K_t lies in H.

On H write ordinary m-dimensional normalized quermassintegrals G_i(K)=V_mixed(K[m−i],B_H[i]) for i=0,…,m, not the ambient W_i. G_{m−j} is a positive dimensional multiple of V_j. For 1≤j≤m and t≤t0, mixed volume monotonicity (replace one copy of K_t−a by rB_H) gives
G_{m−j}(K_t) ≥ r G_{m−j+1}(K_t).
For t≥t0 the same argument with K_t−a⊂R B_H gives
G_{m−j}(K_t) ≤ R G_{m−j+1}(K_t).
Both hold for degenerate high-level sets by mixed volume monotonicity, and empty level sets give zeros. Hence the indices j with finite low-level integral ∫₀^{t0} V_j(K_t)dt form an initial segment (contains j0), whereas those with finite high-level integral ∫_{t0}∞V_j(K_t)dt form a final segment, possibly empty. Their intersection is an interval. For j>m the intrinsic volume vanishes identically.
By layer cake, Q_0(f)=sup f (since V0(K_t)=1 for nonempty K_t and 0 otherwise) and Q_m(f)=∫_H f\,dH^m. Therefore all Q_j, 0≤j≤m are finite iff both endpoint quantities are finite; by conversion to W_i this proves the desired criterion. m=0 is immediate: positive set is a point, Q_0=f(point), and all higher Q_j vanish. This proof includes non-integrable functions, unbounded functions, supports of any dimension, and lower-dimensional high-level sets.

Equivalently in the full-dimensional bounded case, the argument also yields explicit bound: for any positive inball level t0 with radius r, and M=sup f finite, 
∫₀∞ G_i(K_t)dt ≤ r^{−i}∫₀^{t0} |K_t|_m dt + (M−t0)G_i(K_{t0})
≤r^{−i}∫_H f + (M−t0)G_i(K_{t0}).
All terms finite. Thus ordinary boundedness and L¹ in the full support dimension is the sharp direct characterization.

## Realization of every profile
When m≥1 take H=R^m for construction (then isometrically embed and extend by zero if desired). For any desired nonempty integer interval [a,b]⊂{0,…,m}, choose p_low=b+1/2. If a≥1 choose p_high=a−1/2>0 and 
f(x)=|x|^{−p_high} for 0<|x|≤1, |x|^{−p_low} for |x|≥1, f(0)=∞.
If a=0 instead set f=1 on |x|≤1 and |x|^{−p_low} outside. The functions are nonzero, radial nonincreasing, upper semicontinuous (including at center in extended real convention) and tend to zero at infinity. For t∈(0,1] the level-ball radius is t^{−1/p_low}, so ∫₀¹ V_j is finite exactly when j<p_low, i.e. j≤b. In the unbounded case for t>1 radius t^{−1/p_high}, so ∫₁∞ V_j is finite exactly when j>p_high, i.e. j≥a. In the bounded case all high-level terms vanish. This realizes [a,b]. For the empty interval take f(x)=|x|^{−m} with f(0)=∞: then ∫₁∞ t^{−j/m}dt diverges for every j≤m. If m=0 choose any positive finite value at the support point (finite interval {0}) or infinity (empty). Extension by zero off H is upper semicontinuous because H is closed and the restriction on H is usc. The constructed affine hull is exactly H.

An instructive example for m<n: a bounded decaying-on-a-line function with divergent line integral is integrable as an ambient function (ambient L¹ integral zero) yet W_{n−1}(f)=∞. Thus the affine-hull qualifier is indispensable; essential ambient boundedness or integrability alone is not the answer.

## Related work
The original paper provides a radial example, a sufficient radial-majorant condition and a characterization via parallel supremum thickening. The present endpoint criterion is direct, and the profile theorem also treats partial finiteness. Classical mixed-volume monotonicity and layer cake are credited.

## AI usage and reviewers
OpenAI Dot located and read the source, developed and drafted the proof, and screened priority. A separate root Dot independently verified the source, the endpoint argument, every finiteness profile and degenerate cases and returned a full mathematical pass. No formal verification or human review is asserted.

