# Semigroup properties of perpendicular bisectors (Zbăganu, 2016)

## Original problems

Gheorghiță Zbăganu posed the weak bisector semigroup conjecture for dimension at least three in his [2016 CAIM abstract, p. 22](https://www.romai.ro/caim_conf/books_library/book_abs_2016.pdf#page=22). The [2021 author manuscript, printed p. 7](https://ismma.ro/wp-content/uploads/2021/07/No-1-2021-Zbaganu.pdf#page=8) and the [2022 published paper, §4](https://doi.org/10.3390/axioms11030125) ask three questions:
1. Does (M) in dimension at least three imply an inner-product norm?
2. Are (M) and (C) equivalent?
3. Does the boundary-only condition (D) imply (M)?

All three answers are affirmative. In dimensions at least three even the strict-halfspace semigroup condition suffices.

## Proof

Let N be a real norm. For each nonzero a, put L_a={x:N(x)>N(x−a)}, M_a={x:N(x)=N(x−a)}, S_a=L_a∪M_a. The conditions require, for every a≠0,
- (M) S_a+S_a ⊂ S_a;
- (C) (S_a+S_a)∩M_a=∅;
- (D) M_a+M_a ⊂ S_a;
- (M°) L_a+L_a ⊂ L_a.

For any x, the convex coercive function f(t)=N(x+ta) has monotone increments f(t)−f(t−1), strictly negative for sufficiently negative t and strictly positive for sufficiently positive t. Thus S_a on each line parallel to a is a closed upward halfline with its initial point in M_a. Every point of S_a equals m+sa with m∈M_a and s≥0. Under (D), adding two such points gives a point of S_a by the same upward closure; (M)⇒(D) is immediate. If (C) holds and x,y∈S_a with x+y outside S_a, moving x along +ta keeps it in S_a and eventually makes x+y+ta enter S_a. At its first entry it is in M_a, contradiction. Thus (C)⇒(M).

If (D) holds and two distinct points p,q have their entire segment on the unit sphere, choose m=(p+q)/2 and a=(p−q)/2. Both m and −m belong to M_a, whereas their sum 0 is not in S_a. Hence (M) forces strict convexity. For a strictly convex norm, f(t) strictly decreases up to its unique minimum and increases thereafter; except on a line through zero it is strictly convex, and on a line through zero it is a multiple of an absolute value. The equation f(t)=f(t−1) has a unique solution: it must straddle the minimum, where the difference strictly increases. Thus int S_a=L_a. Addition of the interior of a semigroup to itself stays in the interior, so (M)⇒(M°).

Here is the key geometric reduction. Assume only (M°), and work in any three-dimensional subspace Y. Define the open positively homogeneous set
R_a=⋃_{t>0}tL_a.
If z∈L_a and λ≥1, convexity gives N(z−a/λ)<N(z), so λz∈L_a. Any u,v∈R_a therefore have a common positive scaling Tu,Tv∈L_a. Their sum belongs to L_a, proving that R_a is an open convex cone. It contains a but not 0. Since membership of R_a is equivalent to N(x−εa)<N(x) for some ε>0, no x belongs to both R_a and −R_a (otherwise convexity gives N(x)<N(x)). Separate R_a from zero by a nonzero linear functional ℓ_a with ℓ_a≥0 on R_a. Because the cone is open, ℓ_a>0 on R_a and ℓ_a<0 on −R_a; in particular ℓ_a(a)>0. Any h∈ker ℓ_a lies outside both cones and hence satisfies N(h+ta)≥N(h) for every real t.

Consequently P_a(x)=x−ℓ_a(x)a/ℓ_a(a) is a norm-one linear projection of Y with kernel Ra. Its adjoint is a norm-one projection of Y* onto the plane {φ:φ(a)=0}. Every plane in Y* is of this form. One-dimensional subspaces have norm-one projections by Hahn–Banach, and the zero and whole subspaces have contractive projections. Kakutani’s classical characterization [1940, Theorem 3](https://doi.org/10.4099/jjm1924.16.0_93) now says Y* is Euclidean, and so is Y. Since all three-dimensional subspaces of X are Euclidean, the parallelogram identity holds on every pair of vectors; polarization gives an inner product. Completeness is not assumed.

Conversely, an inner-product norm gives S_a={x:2⟨a,x⟩≥N(a)²}, and the sum of two such points strictly satisfies this inequality. This proves (C), and hence (M), (D) and (M°), in dimension at least three. In dimension two, Zbăganu’s Theorem 1 already characterizes (M) as strict convexity and proves (M°) for all norms; his Theorem 2 gives (C) for strictly convex norms. Dimensions zero and one are immediate. This completes the three original questions in all their stated dimensions.

## Scope and related work

The 2016 conjecture and the 2021/2022 Question 1 are the same original question. Questions 2 and 3 are separate printed clauses answered with the same mechanism. The strict-halfspace result is a strengthening, not an additional historical question. The planar characterization and Kakutani's theorem are prior results; the contribution here is the deduction from translated-bisector semigroups and the boundary/sliding equivalences. The Maksa–Volkmann mapping question, which motivated Zbăganu's study, is not a claim of this note.

## AI Usage

OpenAI Dot located and compared the 2016 abstract, 2021 manuscript, 2022 article and classical projection theorem, constructed the cone reduction and checked all dimension and boundary cases.

## AI Reviewers

An independent OpenAI Dot root audit checked the exact original questions, planar prior, boundary halfline arguments, strict-convexity witness, cone separation and contractive projections, and the dual Kakutani reduction.
