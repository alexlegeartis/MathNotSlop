# The Archimedean hat-box theorem in a non-Euclidean norm (Thompson, 1996)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

## Original question

[Thompson, Minkowski Geometry (1996), chapter 10 Problem 50, p.311](https://doi.org/10.1017/CBO9781107325845.012) asks if the Archimedean equality between surface areas of sphere and open circumscribed cylinder in each corresponding slice extends to other Minkowski spaces or characterizes Euclidean space. Use local translation-invariant two-area proportional to Lebesgue area on each plane, norm-isometry invariant with edges of zero area (in particular Busemann and Holmes–Thompson).

## Theorem

The ℓ₁³ unit sphere has the exact equality for six unoriented directions e_i±e_j; precisely these directions have uniform slab-area density. If a normed three-space has uniform slab-area density in every direction, its unit ball is an ellipsoid.

## Octahedron

Let B={|x|+|y|+|z|≤1} and height a=x+y, auxiliary b=x−y. Then B={max(|a|,|b|)+|z|≤1}. Its central h=0 section is the diamond |b|+|z|≤1, equal to the projection parallel to v=(1/2,1/2,0). The cylinder is C={|a|≤1, |b|+|z|≤1}, with bases omitted.

All eight triangular B facets are congruent by norm isometry: denote their common area A. Two facets have vertex heights (1,1,0), two (−1,−1,0), four (1,−1,0). For t∈(0,1), positive-only facets have area At² below t, hence density 2At; mixed facets have upper cap area (A/2)(1−t)², hence density A(1−t). Thus total density is 2·2At+4A(1−t)=4A, also for negative heights by symmetry. There are no atoms. The cylinder's four lateral parallelograms are parallel to octahedron facets and have twice their ordinary area: cross product (1,1,0)×(−1/2,1/2,1)=(1,−1,1) yields √3 compared with triangular facet √3/2. Their Minkowski areas are 2A each, uniform per height, so the total cylinder measure is identically 4A dt. Signed coordinate permutations give all six axes.

## Exact axes

Let a≥b≥c≥0, a>0, denote the ordered magnitudes of height coefficients. If a>b then top cap area is O(s²) near the unique top vertex, so cannot be uniform. If a=b=c the top level contains a facet and has an atom. If a=b>c, at heights c<t<a two facets (a,a,±c) have respective densities 2A(t∓c)/(a∓c)² and two each of (a,−a,±c) have densities A(a−t)/[a(a∓c)]. The derivative of the total density is

\[
\frac{2Ac}{a}[(a-c)^{-2}-(a+c)^{-2}],
\]

strictly positive if c>0. Only c=0 gives uniformity, which is exactly the previously proved class up to signed coordinate permutations and nonzero scale.

## Converse in every direction

Normalize the sphere measure to probability, X with this law, M=E XXᵀ. Each projection uᵀX is uniform on [−h_K(u),h_K(u)], so uᵀ M u=h_K(u)²/3. Positive definiteness follows from interior. The support function is precisely that of √3 M¹/²B₂; hence K is this ellipsoid. Conversely linearly isometric Euclidean spaces have the ordinary hat-box identity with the corresponding invariant norm area and cylinder. The necessity is measure-theoretic and even works in any dimension: if X lies on ∂K then XᵀM⁻¹X=3 almost surely, and taking expectations forces dimension three.

## Scope

Classical Euclidean converses are distinct. Both readings of Thompson's question are addressed (selected axis versus every direction), not a classification of all norms admitting a single axis or novelty claim for Euclidean converse.

## AI Usage

OpenAI Dot developed the octahedral calculation, directional classification and covariance proof, and screened primary and later sources.

## AI Reviewers

Separate OpenAI Dot review checked original question, cap-density and cylindrical-face calculations and the support-function converse. No external or formal verification is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
