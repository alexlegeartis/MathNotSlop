# Cyclic Grid Dissections and Quantitative Rectangle Stability (2009)

In [Ismailescu and Vojdany, 2009, §4 item 1, p. 209](https://web.archive.org/web/20210926120838id_/https://forumgeom.fau.edu/FG2009volume9/FG200919.pdf#page=15), the authors ask whether a cyclic quadrilateral admitting a cyclic (m\times n) grid with a large odd product must be close to a rectangle, and request a quantitative relationship. [Choi, Ismailescu, Lee and Lee, 2019, p. 2](https://arxiv.org/pdf/1908.02251v1#page=2) repeat the question when both odd dimensions grow. Neither specifies a distance. Below we retain our independently derived feasibility criterion and separate normalized Hausdorff and angular conclusions. [He (2026), Theorem 1, Proposition 2 and Theorem 3](https://worldresearchstate.com/research/papers/WRS-P002158/v/1/paper.pdf) had already proved the odd-grid criterion, trapezoid counterexamples and a conditional angular estimate on 3 December 2026.

## Theorems

Consider a strictly convex cyclic quadrilateral ABCD in positive cyclic order. An m×n grid consists of m−1 mutually disjoint straight crosscuts joining sides AB and DC, and n−1 mutually disjoint straight crosscuts joining sides AD and BC. Each family, together with its two boundary sides, is ordered along both crossed sides. Cells are genuine convex quadrilaterals (cuts cannot coincide with boundary or have zero-area cell). This is the source model, not an arbitrary topological tiling.

1. For all odd positive m,n, the exact feasibility criterion below determines whether the grid exists with all mn cells cyclic. Two independent one-dimensional tests, entirely in outer side geometry, are necessary and sufficient. If one grid size is even the two boundary sides of that family must be parallel; the same criterion for an odd remaining family and unrestricted parallel cuts in an even family is sufficient. If both sizes even the source's known rectangle necessity and sufficiency apply.
2. Put N=min(m,n), Δ=diam(Q), and define d_rect(Q)=inf d_H(Q,R), where R ranges over all nondegenerate Euclidean rectangles and d_H is Hausdorff distance on compact subsets. For all cyclic grids (in particular odd m,n),

    d_rect(Q)/Δ ≤ 3 (256/N)^(1/5).

This explicit uniform rate proves normalized Hausdorff closeness as both grid dimensions increase. It does NOT assert the source intended this metric. No optimal exponent or constant claimed.
3. Literal 2009 product-only statement fails even for fixed nonrectangular isosceles trapezoid and n=1 by parallel cuts along bases; this is already implicit in the source and is not separate new count. Even the stronger 2019 both-large version is false if “close” means angular closeness: a family of arbitrarily long height-one 45°/135° isosceles trapezoids admits arbitrary large odd m,n, with 45° angular deviation fixed. Their normalized Hausdorff distance tends to zero, consistent with the stability theorem. The exact feasibility result and metric-dependent outcomes give a quantitative answer without assigning a silent meaning to the historical undefined phrase.

## Proof of exact criterion

Orient every s-cut from AB to DC, including s₀=AD (A→D), s_m=BC (B→C), with direction angle α_i. Orient every t-cut from AD to BC, including t₀=AB (A→B), t_n=DC (D→C), with angle β_j. Strict convexity and cyclic order of distinct endpoints imply every s-cut and t-cut intersect transversely in the interior (except boundary intersections for outer sides) with det(t_j,s_i)>0. This follows by the sign of each pair's endpoints on opposite sides of its chord, in the positive cyclic order. In each family the boundary endpoint order is the same at both opposite sides (otherwise two chords cross). Within each family all oriented directions lie in an open semicircle, since the two opposite crossed sides are disjoint compact segments separable by a line with positive margin. Fix lifts of α_i in (β₀,β₀+π) and β_j in (α₀−π,α₀). Since det(t_j,s_i)>0 and their angle differences are in (−π,2π), indeed 0<α_i−β_j<π for every pair. In particular with AB angle zero, α₀=A, α_m=π−B, β_n=A−B, where A,B denote the corresponding interior corner angles (because Q cyclic).

The cell between s_i,s_{i+1} and t_j,t_{j+1} has one pair of opposite interior angles α_i−β_j and α_{i+1}−β_{j+1}; they sum to π iff that cell is cyclic. Therefore every cell is cyclic iff

    α_i+α_{i+1}−β_j−β_{j+1}=π              (1)

for every i,j. This forces the directions within each family to alternate with period two, since fixing one j makes α_i+α_{i+1} constant, and fixing i similarly determines β_j+β_{j+1}. For odd m the alternating angles must equal those of AD and BC respectively, and for odd n those of AB and DC respectively. Conversely choosing these alternating directions in noncrossing cuts of the two families suffices for (1) because the outer Q itself is cyclic. The two family existence problems are independent: any pair of individually ordered, disjoint crosscut families give the grid, since by convexity each chord in one family intersects precisely once every chord in other family, ordered by endpoint indices. Each cell has the stated four distinct corners and nonempty interior by strict endpoint order, and is their convex hull (intersect respective strips). Thus the first two-dimensional problem reduces exactly to two independent tests described next.

For the s-family parameterize the crossed sides AB and DC by x,y∈[0,1] increasing A→B and D→C. A line through the x-point parallel to AD intersects the supporting line of DC at y=f₀(x)=a x. A line through the x-point parallel to BC does so at y=f₁(x)=b x+1−b. Explicitly, with det the two-dimensional signed determinant,

    a = det(B−A,D−A)/det(C−D,D−A),
    b = det(B−A,C−B)/det(C−D,C−B).

Both are positive: all four determinants are strictly positive by the corresponding strict convex corner rotation. If AD and BC parallel, f₀=f₁ and a=b=1. Otherwise f₀=f₁ cannot hold at any x∈[0,1]: if projections along the two distinct directions agree, the original point on AB and projected point on DC must coincide, requiring the intersection of supporting lines AB,DC to lie on AB, impossible in strict convex quadrilateral (all vertices on one strict side of opposite support line). In particular f₀−f₁ has constant strict sign throughout [0,1], which evaluated at 0,1 means either both a,b>1 or both a,b<1. This also covers AB∥DC.

For m=2r+1, an alternating disjoint family exists precisely when there are strict orders

    0=x₀<x₁<...<x_m=1,
    0=y₀<y₁<...<y_m=1,   y_i=f_{i mod 2}(x_i).       (2)

The criterion for parallel case a=b=1 is automatic. In the case a,b>1, let

    G(x)=f₁⁻¹(f₀(x))=(a x+b−1)/b.

On [0,1] G(x)>x. Each transition from even i to odd i+1 requires x_{i+1}>G(x_i) and hence implies the strict x-order; each reverse transition only requires x_{i+1}>x_i, since f₀(x_i)>f₁(x_i). Applying these inequalities successively, including last transition to x_m=1, gives necessity G^{r+1}(0)<1. Similarly, if a,b<1, define

    G(x)=f₀⁻¹(f₁(x))=(b x+1−b)/a.

Then G(x)>x on [0,1]; active transitions are from odd to even, r in number, and the criterion becomes G^r(0)<1. Note G(0)>0 and G is increasing in either sign case, so its orbit of zero is increasing even when extended to R. Under the respective displayed strict condition, all the minimal iterates used lie in [0,1). The criterion is sufficient: for i=0,...,m−2 set recursively x_{i+1}=max{x_i,f_{i+1 mod 2}^{−1}(f_{i mod 2}(x_i))}+η, for a sufficiently small η>0, and x_m=1. At η=0 this weak recursion lands at the displayed final G-iterate (including a weak final step); continuity and the strict gap below 1 ensure for η small the proposed x_m=1 strictly exceeds both requirements on the actual last step. All intermediate steps then have strict x- and y-order by formula, giving (2); since y endpoints are 0,1, intermediate y∈(0,1). The affine iterates can of course be explicitly evaluated as c∑_{k=0}^{k0−1}q^k for G(x)=qx+c, with value 0 for k0=0. This is an exact condition for any odd m.

For t-family use the same test after cyclic relabelling of the quadrilateral so that crossed sides are AD and BC and boundary sides AB and DC. The two tests jointly exactly characterize original odd grid feasibility. In even m (respectively n), alternating angle condition (1) forces α_m=α₀ (respectively β_n=β₀), so boundary sides parallel. If this condition holds and other family dimension odd, simply take all even-family cuts parallel to its boundary sides; equation (1) still holds with the odd-family alternating directions since outer Q cyclic, giving sufficiency of the odd test. If both dimensions even, boundaries parallel in both directions force parallelogram, cyclic parallelogram rectangle, for which arbitrary rectangular grid exists. This credits known 2009 Theorem 5 and does not claim that result new.

## Proof of uniform quantitative normalized Hausdorff stability

We use a simple bounded-total-variation inequality for each family. Denote crossed side lengths by L₁,L₂, their compact segment distance by d>0, and the directions of the two alternating s-cut vectors by α₀,α₁ (for odd m these are opposite outer side directions). Write v_i = endpoint on DC minus endpoint on AB for i=0,...,m. Monotone order of endpoints gives

    ∑_{i=0}^{m−1}|v_{i+1}−v_i|
      ≤ ∑ endpoint increments on AB + ∑ increments on DC
      = L₁+L₂.

Also |v_i|≥d. For each adjacent pair of alternating directions, their vector difference has magnitude at least d |sin(α₁−α₀)| by taking the projection orthogonal to the other vector. Hence m d |sin(α₁−α₀)|≤L₁+L₂. If m even, opposite boundary directions coincide, so the exact same inequality with sine of the *outer* opposite side mismatch is trivial. Consequently for every grid (including even dimensions),

    m dist(AB,DC) |sin(A+B−π)| ≤ AB+DC,
    n dist(AD,BC) |sin(A−B)| ≤ AD+BC.              (3)

Here the cyclic corner relation gave α_m−α₀=π−B−A and β_n−β₀=A−B. Each RHS is at most 2Δ. Both identities also hold after cyclic relabelling. They give explicit quantitative shape-dependent constraints.

Now fix N=min(m,n) and assume N≥256, set ε=(256/N)^(1/5)≤1. If area(Q)<εΔ², choose points P,Q₀ realizing diameter Δ. Every X in quadrilateral is within 2εΔ of the line PQ₀, since triangle PQ₀X is contained in the quadrilateral and has area (Δ/2) times altitude. Its projection onto PQ₀ lies on the segment: going beyond either endpoint yields distance from the opposite endpoint greater than Δ. Conversely the segment is in the quadrilateral. A rectangle with base that segment and very small positive width (e.g. εΔ) is within 3εΔ of it in Hausdorff distance by triangle inequality. Hence d_rect(Q)≤3εΔ here.

Suppose area(Q)≥εΔ². First we show every side length ≥s=εΔ/4. It suffices by relabelling to exclude ℓ=AD<s. Since the diagonal AC splits Q into triangles ABC and ACD, and area ACD≤ℓΔ/2<εΔ²/8, we have area ABC>7εΔ²/8. Thus dist(A,line BC)=2 area ABC/BC>7εΔ/4. Every point of AD has distance at least dist(A,line BC)−ℓ>3εΔ/2 from BC, so dist(AD,BC)>3εΔ/2. Further,

    |det(B−A,C−D)| ≥ |det(B−A,C−A)|−|det(B−A,D−A)|
       > (7/4−1/4) εΔ² = (3/2) εΔ².

Dividing by |AB||DC|≤Δ², the sine of the mismatch between AB and DC is strictly greater than 3ε/2. The second inequality (3) therefore implies n (9/4) ε²Δ < 2Δ, impossible because n≥N and Nε²≥256. Cyclic relabelling gives the same contradiction for every side. The argument works independently of aspect ratio or near degeneracy.

Both diagonals also have length ≥s: each diagonal is a chord of the circumcircle, and at least one of the other two vertices lies on its shorter closed arc (possibly semicircle). That arc is split into two subarcs, each no longer than the shorter arc; the two adjacent side chords are therefore no longer than the diagonal. From a larger triangle in either diagonal split (area at least εΔ²/2), the circumradius ρ satisfies ρ=(product of its three side lengths)/(4 area)≤Δ/(2ε).

For any vertex X and supporting line through opposite side endpoints Y,Z, the cyclic triangle XYZ has altitude

    dist(X,line YZ)=|XY||XZ|/(2ρ) ≥ s²/(2ρ) ≥ ε³ Δ/16,

using side or diagonal length ≥s and the area formula abc/(4ρ). All points on opposite side lie on the same side of each supporting line, hence their signed distances interpolate those of endpoints; this gives each compact opposite side pair distance ≥ε³Δ/16. Apply (3) to obtain

    |sin(A+B−π)|, |sin(A−B)| ≤ 32/(N ε³)=ε²/8.       (4)

We must rule out angle differences near ±π, not silently equate sine small with angle small. For every interior angle θ, its sine equals the opposite diagonal length divided by 2ρ, hence ≥ε²/4, using the inscribed angle theorem. Since sin θ≤min(θ,π−θ), put h=ε²/4 and A,B∈[h,π−h]. Both differences A+B−π and A−B belong to [−π+2h,π−2h]. For h≤1/4, sin(2h)>h; (4) has right side h/2. Therefore both differences have absolute value ≤arcsin(ε²/8)≤ε²/4. Consequently |A−π/2|,|B−π/2|≤ε²/4 too, by half the sum/difference.

Place A at (0,0), B=(a,0), a=AB, and put d=AD. Consider the rectangle with vertices (0,0),(a,0),(a,d),(0,d). Vertex D of Q has horizontal coordinate d cos A, vertical d sin A, so its distance to (0,d) is ≤d |A−π/2|≤Δ ε²/4. Vertex C's horizontal coordinate differs from a by at most BC |B−π/2|≤Δ ε²/4, while its vertical coordinate differs from d by at most |D_y−d|+DC |A−B|≤Δ ε²/2 (since orientation D→C is A−B). Thus C lies within 3Δ ε²/4 of (a,d). These matched vertex estimates imply Hausdorff distance of the convex hulls ≤max matched error by convex combinations. Therefore d_rect(Q)≤3Δ ε²/4≤3εΔ as desired. For N<256 the stated bound is immediate, as the diameter segment lies in Q, all Q within Δ of it, and arbitrarily thin nondegenerate rectangles approximate that segment; so d_rect(Q)≤Δ. This completes the explicit rate. ∎

## Product/angle counterexamples

Any fixed isosceles trapezoid Q not a rectangle can be cut into arbitrary odd numbers of cyclic isosceles trapezoids via lines parallel to bases. Thus mn can diverge with one dimension equal to 1 and Q fixed. For any fixed nonrectangular trapezoid d_rect(Q)>0: a sequence of rectangles approaching it in Hausdorff distance would have bounded vertices and admit a converging rectangle subsequence (allowing collapsed dimensions), whose limit is either a rectangle or a segment/point. This cannot equal nondegenerate nonrectangular Q. This counterexample is elementary and already follows from the original constructions; it is not claimed as new.

Even both dimensions large does not force corner angles close to π/2. Given any odd m≥3 and any odd n≥3 choose trapezoid (0,0),(L,0),(L−1,1),(1,1), L=3m. Let s_i join (iL/m,0) to (iL/m+(−1)^i,1), i=0,...,m. The outer sides s₀,s_m match because m is odd. The upper endpoint increments are L/m±2≥1; lower increments L/m=3; cuts are mutually disjoint and inside Q. Their directions alternate π/4 and 3π/4. The t-family comprises n−1 horizontal cuts at heights j/n. Formula (1) proves every cell cyclic. All four original angles are π/4 or 3π/4, independently of m,n. Thus angular stability uniform over changing aspect ratios is false, whereas normalized Hausdorff stability holds. A fixed Q carrying arbitrarily large both dimensions must itself be a rectangle by (3), reflecting the natural fixed-shape interpretation.

## Related work and scope

The original paper's Theorems 5–7 give the even-grid restrictions and sufficient conditions for particular odd dimensions. The alternating-direction property is also known for planar circular strips, as in [Bobenko–Fairley, 2023 preprint, Proposition 4.12](https://arxiv.org/pdf/2312.04341v1#page=22), published in [Discrete & Computational Geometry 75 (2026), 241–290](https://doi.org/10.1007/s00454-025-00724-7). We include an elementary derivation but do not claim the property itself as new. The exact affine-iterate criterion and trapezoid examples are independent rediscoveries of He’s 3 December 2026 results. The additional strengthening here is the uniform normalized Hausdorff estimate, without a lower bound on the four consecutive half-arcs; He’s quantitative angular estimate assumes such a bound. The original question did not prescribe a metric, so we do not claim first resolution of it. The 2019 paper settles the distinct tangential question and repeats the cyclic question; there is no claim here concerning tangential grids or arbitrary angle-class grids. The original undefined metric is not silently assigned a meaning, and the literature comparison is scoped rather than a claim of exhaustive precedence.

## AI Usage

OpenAI Dot developed the affine feasibility criterion, the quantitative stability argument, the examples and the exposition.

## AI Reviewers

A separate OpenAI researcher independently checked the original 2009 and 2019 statements, the proof and related literature, including the prior circular-strip alternation result. No proof-assistant verification or human peer review is claimed.

He, Zixuan. 2026. “Exact Odd-Grid Criteria and Degeneration in Rectangular Arc Packings.” WRS Research, WRS-P002158, version 1, 3 December. <https://doi.org/10.5281/zenodo.24796971>.
